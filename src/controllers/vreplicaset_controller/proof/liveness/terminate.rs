// Copyright 2022 VMware, Inc.
// SPDX-License-Identifier: MIT
#![allow(unused_imports)]
use crate::kubernetes_api_objects::spec::prelude::*;
use crate::kubernetes_cluster::spec::{
    api_server::{state_machine::*, types::*},
    cluster::*,
    controller::types::*,
    message::*
};
use crate::temporal_logic::{defs::*, rules::*};
use crate::vreplicaset_controller::{
    model::{install::*, reconciler::*},
    trusted::{liveness_theorem::*, spec_types::*, step::*},
    proof::{helper_invariants, helper_lemmas, liveness::{api_actions::*}, predicate::*},
};
use vstd::prelude::*;

verus! {

pub proof fn reconcile_eventually_terminates(
    spec: TempPred<ClusterState>, cluster: Cluster, controller_id: int
)
    requires
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        spec.entails(tla_forall(|i| cluster.api_server_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.builtin_controllers_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.schedule_controller_reconcile().weak_fairness((controller_id, i)))),
        spec.entails(tla_forall(|i| cluster.external_next().weak_fairness((controller_id, i)))),
        spec.entails(always(lift_state(Cluster::there_is_no_request_msg_to_external_from_controller(controller_id)))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
        spec.entails(always(lift_state(Cluster::crash_disabled(controller_id)))),
        spec.entails(always(lift_state(Cluster::req_drop_disabled()))),
        spec.entails(always(lift_state(Cluster::pod_monkey_disabled()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_unique_id()))),
        spec.entails(always(lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()))),
        spec.entails(always(lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()))),
        spec.entails(always(lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()))),
        spec.entails(always(lift_state(Cluster::cr_objects_in_reconcile_satisfy_state_validation::<VReplicaSetView>(controller_id)))),
        spec.entails(always(lift_state(Cluster::cr_objects_in_reconcile_have_correct_kind::<VReplicaSetView>(controller_id)))),
        spec.entails(always(tla_forall(|vrs: VReplicaSetView| lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref()))))),
        spec.entails(always(tla_forall(|vrs: VReplicaSetView| 
            lift_state(Cluster::no_pending_req_msg_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::Init)
            ))))),
        spec.entails(always(tla_forall(|vrs: VReplicaSetView| 
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::AfterListPods)
            ))))),
        spec.entails(always(tla_forall(|vrs: VReplicaSetView| 
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                unwrap_local_state_closure(
                    |s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod
                )
            ))))),
        spec.entails(always(tla_forall(|vrs: VReplicaSetView| 
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                unwrap_local_state_closure(
                    |s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod
                )
            ))))),
        spec.entails(always(tla_forall(|vrs: VReplicaSetView| 
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::AfterUpdateVRSStatus)
            ))))),
    ensures
        spec.entails(tla_forall(|key: ObjectRef|
            true_pred().leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(key)))
        )),
{
    let post = |key: ObjectRef|
        true_pred().leads_to(lift_state(
            |s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(key)
        ));

    assert forall |key: ObjectRef| spec.entails(#[trigger] post(key)) by {

        // Unwrap tla_foralls for all relevant preconditions for VReplicaSetView
        assert forall |vrs: VReplicaSetView| #![auto]
        spec.entails(always(
            lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref()))
        )) by {
            always_tla_forall_apply::<ClusterState, VReplicaSetView>(
                spec,
                |vrs: VReplicaSetView|
                lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref())),
                vrs
            );
        }

        assert forall |vrs: VReplicaSetView| #![auto]
        spec.entails(always(
            lift_state(Cluster::no_pending_req_msg_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::Init)
            ))
        )) by {
            always_tla_forall_apply::<ClusterState, VReplicaSetView>(
                spec,
                |vrs: VReplicaSetView|
                lift_state(Cluster::no_pending_req_msg_at_reconcile_state(
                    controller_id,
                    vrs.object_ref(),
                    at_step_closure(VReplicaSetRecStepView::Init)
                )),
                vrs
            );
        }

        assert forall |vrs: VReplicaSetView| #![auto]
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::AfterListPods)
            ))
        )) by {
            always_tla_forall_apply::<ClusterState, VReplicaSetView>(
                spec,
                |vrs: VReplicaSetView|
                lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                    controller_id,
                    vrs.object_ref(),
                    at_step_closure(VReplicaSetRecStepView::AfterListPods)
                )),
                vrs
            );
        }

        assert forall |vrs: VReplicaSetView| #![auto]
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                unwrap_local_state_closure(
                    |s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod
                )
            ))
        )) by {
            always_tla_forall_apply::<ClusterState, VReplicaSetView>(
                spec,
                |vrs: VReplicaSetView|
                lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                    controller_id,
                    vrs.object_ref(),
                    unwrap_local_state_closure(
                        |s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod
                    )
                )),
                vrs
            );
        }

        assert forall |vrs: VReplicaSetView| #![auto]
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                unwrap_local_state_closure(
                    |s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod
                )
            ))
        )) by {
            always_tla_forall_apply::<ClusterState, VReplicaSetView>(
                spec,
                |vrs: VReplicaSetView|
                lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                    controller_id,
                    vrs.object_ref(),
                    unwrap_local_state_closure(
                        |s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod
                    )
                )),
                vrs
            );
        }

        assert forall |vrs: VReplicaSetView| #![auto]
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::AfterUpdateVRSStatus)
            ))
        )) by {
            always_tla_forall_apply::<ClusterState, VReplicaSetView>(
                spec,
                |vrs: VReplicaSetView|
                lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                    controller_id,
                    vrs.object_ref(),
                    at_step_closure(VReplicaSetRecStepView::AfterUpdateVRSStatus)
                )),
                vrs
            );
        }
        // End unwrapping foralls.

        if key.kind == VReplicaSetView::kind() {
            let vrs = make_vrs();
            let vrs_with_key = VReplicaSetView {
                metadata: ObjectMetaView {
                    name: Some(key.name),
                    namespace: Some(key.namespace),
                    ..vrs.metadata
                },
                ..vrs
            };
            assert(key == vrs_with_key.object_ref());

            reconcile_eventually_terminates_on_vrs_object(
                spec, vrs_with_key, cluster, controller_id
            );
        } else {
            always_weaken(
                spec,
                lift_state(Cluster::cr_objects_in_reconcile_have_correct_kind::<VReplicaSetView>(controller_id)),
                lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(key))
            );

            let terminated_vrs = |s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(key);
            assert forall |ex|
            spec.entails(always(lift_state(terminated_vrs)))
            implies
                #[trigger] spec.implies(always(
                true_pred().and(true_pred()).and(true_pred())
                .implies(later(lift_state(terminated_vrs)))
                )).satisfied_by(ex) by {
            if spec.satisfied_by(ex) {
                assert forall |n: nat|
                spec.satisfied_by(ex)
                && spec.entails(always(lift_state(terminated_vrs)))
                implies
                    #[trigger] true_pred().and(true_pred()).and(true_pred())
                    .implies(later(lift_state(terminated_vrs))).satisfied_by(ex.suffix(n)) by {
                    assert(valid(spec.implies(always(lift_state(terminated_vrs)))));
                    assert(spec.implies(always(lift_state(terminated_vrs))).satisfied_by(ex));
                    assert(always(lift_state(terminated_vrs)).satisfied_by(ex));
                    assert(lift_state(terminated_vrs).satisfied_by(ex.suffix(n + 1)));
                }
            }
            }

            entails_implies_leads_to(spec, always(true_pred()), true_pred());
            wf1_variant_temp(
                spec,
                true_pred(),
                true_pred(),
                true_pred(),
                lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(key)),
            );
        }
    }

    spec_entails_tla_forall(
        spec,
        post
    );
}

pub proof fn reconcile_eventually_terminates_on_vrs_object(
    spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int
)
    requires
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        spec.entails(tla_forall(|i| cluster.api_server_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.builtin_controllers_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.schedule_controller_reconcile().weak_fairness((controller_id, i)))),
        spec.entails(tla_forall(|i| cluster.external_next().weak_fairness((controller_id, i)))),
        spec.entails(always(lift_state(Cluster::there_is_no_request_msg_to_external_from_controller(controller_id)))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
        spec.entails(always(lift_state(Cluster::crash_disabled(controller_id)))),
        spec.entails(always(lift_state(Cluster::req_drop_disabled()))),
        spec.entails(always(lift_state(Cluster::pod_monkey_disabled()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_unique_id()))),
        spec.entails(always(lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()))),
        spec.entails(always(lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()))),
        spec.entails(always(lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()))),
        spec.entails(always(lift_state(Cluster::cr_objects_in_reconcile_satisfy_state_validation::<VReplicaSetView>(controller_id)))),
        spec.entails(always(lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref())))),
        spec.entails(always(
            lift_state(Cluster::no_pending_req_msg_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::Init)
            )))),
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::AfterListPods)
            )))),
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                unwrap_local_state_closure(
                    |s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod
                )
            )))),
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                unwrap_local_state_closure(
                    |s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod
                )
            )))),
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::AfterUpdateVRSStatus)
            )))),
    ensures
        spec.entails(true_pred().leads_to(
            lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref()))
        )),
{
    VReplicaSetReconcileState::marshal_preserves_integrity();
    let reconcile_idle = |s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref());
    let key = vrs.object_ref();

    // cluster.controller_models.contains_pair implies contains_key and kind matches
    assert(cluster.controller_models.contains_key(controller_id));
    assert(cluster.controller_models[controller_id] == vrs_controller_model());
    assert(cluster.reconcile_model(controller_id).kind == VReplicaSetView::kind());
    assert(key.kind == VReplicaSetView::kind());

    // 1. Done ~> idle and Error ~> idle
    cluster.lemma_reconcile_done_leads_to_reconcile_idle(spec, controller_id, key);
    cluster.lemma_reconcile_error_leads_to_reconcile_idle(spec, controller_id, key);

    // Convert reconciler_reconcile_done/error to at_step_state_pred(Done/Error)
    temp_pred_equality(
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Done)),
        lift_state(cluster.reconciler_reconcile_done(controller_id, key))
    );
    temp_pred_equality(
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error)),
        lift_state(cluster.reconciler_reconcile_error(controller_id, key))
    );
    // idle == reconcile_idle
    temp_pred_equality(
        lift_state(Cluster::reconcile_idle(controller_id, key)),
        lift_state(reconcile_idle)
    );

    // 2. AfterUpdateVRSStatus ~> idle
    lemma_from_after_update_vrs_status_to_reconcile_idle(spec, vrs, cluster, controller_id);

    // 3. after_create_pod_rank(0) ~> idle and after_delete_pod_rank(0) ~> idle
    lemma_from_after_create_or_delete_pod_rank_zero_to_reconcile_idle(spec, vrs, cluster, controller_id);

    // 4. For all n > 0: after_create_pod_rank(n) ~> after_create_pod_rank(n-1)
    assert forall |n: nat| n > 0 implies
        spec.entails(lift_state(#[trigger] after_create_pod_rank(controller_id, vrs, n))
            .leads_to(lift_state(after_create_pod_rank(controller_id, vrs, (n - 1) as nat)))) by {
        lemma_from_after_create_pod_rank_n_to_create_pod_rank_n_minus_1(
            spec, vrs, cluster, controller_id, n
        );
    }

    // leads_to_rank_step_one: for all n, after_create_pod_rank(n) ~> after_create_pod_rank(0)
    leads_to_rank_step_one(spec, |n: nat| lift_state(after_create_pod_rank(controller_id, vrs, n)));

    // For all n: after_create_pod_rank(n) ~> after_create_pod_rank(0) ~> idle
    assert forall |n: nat| #![auto]
        spec.entails(lift_state(after_create_pod_rank(controller_id, vrs, n))
            .leads_to(lift_state(reconcile_idle))) by {
        assert(spec.entails((|n: nat| lift_state(after_create_pod_rank(controller_id, vrs, n)))(n)
            .leads_to((|n: nat| lift_state(after_create_pod_rank(controller_id, vrs, n)))(0))));
        leads_to_trans_n!(
            spec,
            lift_state(after_create_pod_rank(controller_id, vrs, n)),
            lift_state(after_create_pod_rank(controller_id, vrs, 0)),
            lift_state(reconcile_idle)
        );
    }

    // For all n: at_step_state_pred(AfterCreatePod(n)) ~> idle
    assert forall |n: nat| #![auto]
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n)))
            .leads_to(lift_state(reconcile_idle))) by {
        entails_implies_leads_to(
            spec,
            lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n))),
            lift_state(after_create_pod_rank(controller_id, vrs, n))
        );
        leads_to_trans_n!(
            spec,
            lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n))),
            lift_state(after_create_pod_rank(controller_id, vrs, n)),
            lift_state(reconcile_idle)
        );
    }

    // 5. Same for delete
    assert forall |n: nat| n > 0 implies
        spec.entails(lift_state(#[trigger] after_delete_pod_rank(controller_id, vrs, n))
            .leads_to(lift_state(after_delete_pod_rank(controller_id, vrs, (n - 1) as nat)))) by {
        lemma_from_after_delete_pod_rank_n_to_delete_pod_rank_n_minus_1(
            spec, vrs, cluster, controller_id, n
        );
    }

    leads_to_rank_step_one(spec, |n: nat| lift_state(after_delete_pod_rank(controller_id, vrs, n)));

    assert forall |n: nat| #![auto]
        spec.entails(lift_state(after_delete_pod_rank(controller_id, vrs, n))
            .leads_to(lift_state(reconcile_idle))) by {
        assert(spec.entails((|n: nat| lift_state(after_delete_pod_rank(controller_id, vrs, n)))(n)
            .leads_to((|n: nat| lift_state(after_delete_pod_rank(controller_id, vrs, n)))(0))));
        leads_to_trans_n!(
            spec,
            lift_state(after_delete_pod_rank(controller_id, vrs, n)),
            lift_state(after_delete_pod_rank(controller_id, vrs, 0)),
            lift_state(reconcile_idle)
        );
    }

    assert forall |n: nat| #![auto]
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n)))
            .leads_to(lift_state(reconcile_idle))) by {
        entails_implies_leads_to(
            spec,
            lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n))),
            lift_state(after_delete_pod_rank(controller_id, vrs, n))
        );
        leads_to_trans_n!(
            spec,
            lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n))),
            lift_state(after_delete_pod_rank(controller_id, vrs, n)),
            lift_state(reconcile_idle)
        );
    }

    // 6. AfterListPods ~> idle
    lemma_from_after_list_pods_to_reconcile_idle(spec, vrs, cluster, controller_id);

    // 7. Init ~> idle (Init goes to AfterListPods with no pending req)
    let state_after_init = |s_marshalled: ReconcileLocalState| {
        let s = VReplicaSetReconcileState::unmarshal(s_marshalled).unwrap();
        ||| s.reconcile_step == VReplicaSetRecStepView::AfterListPods
        ||| s.reconcile_step == VReplicaSetRecStepView::Done
    };

    or_leads_to_combine_and_equality!(
        spec,
        lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_init)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterListPods)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Done));
        lift_state(reconcile_idle)
    );

    cluster.lemma_from_init_state_to_next_state_to_reconcile_idle(
        spec, controller_id, key,
        at_step_closure(VReplicaSetRecStepView::Init),
        state_after_init
    );

    // 8. idle ~> idle (trivially)
    entails_implies_leads_to(spec, lift_state(reconcile_idle), lift_state(reconcile_idle));

    // 9. Combine everything using lemma_true_equal_to_reconcile_idle_or_at_any_state
    lemma_true_equal_to_reconcile_idle_or_at_any_state(vrs, controller_id);

    let create_exists: TempPred<ClusterState> = tla_exists(|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n))));
    let delete_exists: TempPred<ClusterState> = tla_exists(|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n))));

    leads_to_exists_intro(
        spec,
        |n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n))),
        lift_state(reconcile_idle)
    );

    leads_to_exists_intro(
        spec,
        |n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n))),
        lift_state(reconcile_idle)
    );

    or_leads_to_combine_and_equality!(
        spec,
        true_pred::<ClusterState>(),
        lift_state(reconcile_idle),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Init)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterListPods)),
        create_exists,
        delete_exists,
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterUpdateVRSStatus)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Done)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error));
        lift_state(reconcile_idle)
    );
}

pub open spec fn at_step_state_pred(controller_id: int, vrs: VReplicaSetView, step: VReplicaSetRecStepView) -> StatePred<ClusterState> {
    Cluster::at_expected_reconcile_states(
        controller_id, vrs.object_ref(), 
        |s: ReconcileLocalState| {
            let unmarshalled_state = VReplicaSetReconcileState::unmarshal(s).unwrap();
            unmarshalled_state.reconcile_step == step
        }
    )
}

pub open spec fn after_create_pod_rank(controller_id: int, vrs: VReplicaSetView, diff: nat) -> StatePred<ClusterState> {
    |s: ClusterState| {
        ||| at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(diff))(s)
        // There may have been an error as well.
        ||| at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error)(s)
    }
}

pub open spec fn after_delete_pod_rank(controller_id: int, vrs: VReplicaSetView, diff: nat) -> StatePred<ClusterState> {
    |s: ClusterState| {
        ||| at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(diff))(s)
        // There may have been an error as well.
        ||| at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error)(s)
    }
}

pub proof fn lemma_from_after_update_vrs_status_to_reconcile_idle(
    spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int
)
    requires
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        spec.entails(tla_forall(|i| cluster.api_server_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.builtin_controllers_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.external_next().weak_fairness((controller_id, i)))),
        spec.entails(tla_forall(|i| cluster.schedule_controller_reconcile().weak_fairness((controller_id, i)))),
        spec.entails(always(lift_state(Cluster::there_is_no_request_msg_to_external_from_controller(controller_id)))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
        spec.entails(always(lift_state(Cluster::crash_disabled(controller_id)))),
        spec.entails(always(lift_state(Cluster::req_drop_disabled()))),
        spec.entails(always(lift_state(Cluster::pod_monkey_disabled()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_unique_id()))),
        spec.entails(always(lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()))),
        spec.entails(always(lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()))),
        spec.entails(always(lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()))),
        spec.entails(always(lift_state(Cluster::cr_objects_in_reconcile_satisfy_state_validation::<VReplicaSetView>(controller_id)))),
        spec.entails(always(lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref())))),
        // Makes sure there is a message in flight, so we can progress to the next state.
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::AfterUpdateVRSStatus)
            )))),
        // The next state will lead to reconcile_idle
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Done))
            .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error))
            .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
    ensures
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterUpdateVRSStatus))
            .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
{
    VReplicaSetView::marshal_preserves_integrity();
    VReplicaSetReconcileState::marshal_preserves_integrity();

    let state_after_update_status = |s_marshalled: ReconcileLocalState| {
        let s = VReplicaSetReconcileState::unmarshal(s_marshalled).unwrap();
        ||| s.reconcile_step == VReplicaSetRecStepView::Done
        ||| s.reconcile_step == VReplicaSetRecStepView::Error
    };

    temp_pred_equality(
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterUpdateVRSStatus)),
        lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), at_step_closure(VReplicaSetRecStepView::AfterUpdateVRSStatus)))
    );
    cluster.lemma_from_some_state_to_arbitrary_next_state(spec, controller_id, vrs.object_ref(), at_step_closure(VReplicaSetRecStepView::AfterUpdateVRSStatus), state_after_update_status);
    or_leads_to_combine_and_equality!(
        spec, lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_update_status)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Done)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error));
        lift_state(|s: ClusterState| { !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref()) })
    );

    leads_to_trans_n!(
        spec,
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterUpdateVRSStatus)),
        lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_update_status)),
        lift_state(|s: ClusterState| { !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref()) })
    );
}

pub proof fn lemma_from_after_create_or_delete_pod_rank_zero_to_reconcile_idle(
    spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int
)
    requires
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        spec.entails(tla_forall(|i| cluster.api_server_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.builtin_controllers_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.external_next().weak_fairness((controller_id, i)))),
        spec.entails(tla_forall(|i| cluster.schedule_controller_reconcile().weak_fairness((controller_id, i)))),
        spec.entails(always(lift_state(Cluster::there_is_no_request_msg_to_external_from_controller(controller_id)))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
        spec.entails(always(lift_state(Cluster::crash_disabled(controller_id)))),
        spec.entails(always(lift_state(Cluster::req_drop_disabled()))),
        spec.entails(always(lift_state(Cluster::pod_monkey_disabled()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_unique_id()))),
        spec.entails(always(lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()))),
        spec.entails(always(lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()))),
        spec.entails(always(lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()))),
        spec.entails(always(lift_state(Cluster::cr_objects_in_reconcile_satisfy_state_validation::<VReplicaSetView>(controller_id)))),
        spec.entails(always(lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref())))),
        // Makes sure there is a message in flight, so we can progress to the next state.
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                unwrap_local_state_closure(
                    |s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod
                )
            )))),
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                unwrap_local_state_closure(
                    |s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod
                )
            )))),
        // The next state will lead to reconcile_idle
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterUpdateVRSStatus))
            .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Done))
            .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error))
            .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
    ensures
        spec.entails(lift_state(after_create_pod_rank(controller_id, vrs, 0))
            .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
        spec.entails(lift_state(after_delete_pod_rank(controller_id, vrs, 0))
            .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
{
    VReplicaSetReconcileState::marshal_preserves_integrity();
    let reconcile_idle = |s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref());

    // --- AfterCreatePod(0) ~> idle ---
    // The next state after AfterCreatePod(0): AfterUpdateVRSStatus or Error
    let state_after_create_zero = |s_marshalled: ReconcileLocalState| {
        let s = VReplicaSetReconcileState::unmarshal(s_marshalled).unwrap();
        ||| s.reconcile_step == VReplicaSetRecStepView::AfterUpdateVRSStatus
        ||| s.reconcile_step == VReplicaSetRecStepView::Error
    };

    // Get `always(pending_req_in_flight_or_resp_in_flight at AfterCreatePod(0))` from lemma
    lemma_from_pending_req_in_flight_or_resp_in_flight_at_all_create_to_create_n(
        spec, vrs, cluster, controller_id, 0
    );

    // Prove AfterUpdateVRSStatus | Error ~> idle from preconditions
    or_leads_to_combine_and_equality!(
        spec,
        lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_create_zero)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterUpdateVRSStatus)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error));
        lift_state(reconcile_idle)
    );

    // Prove transition property: from AfterCreatePod(0), always goes to state_after_create_zero
    VReplicaSetView::marshal_preserves_integrity();
    assert(cluster.controller_models[controller_id] == vrs_controller_model());
    assert forall |input_cr, resp_o, s: ReconcileLocalState|
        at_step_closure(VReplicaSetRecStepView::AfterCreatePod(0))(s)
        implies state_after_create_zero((cluster.reconcile_model(controller_id).transition)(input_cr, resp_o, s).0) by {
        let s_um = VReplicaSetReconcileState::unmarshal(s)->Ok_0;
        let cr_um = VReplicaSetView::unmarshal(input_cr)->Ok_0;
        let (s_prime_um, _) = reconcile_core(cr_um, None, s_um); // diff=0 case: Error or AfterUpdateVRSStatus
    };

    // AfterCreatePod(0) ~> AfterUpdateVRSStatus | Error ~> idle
    cluster.lemma_from_some_state_to_arbitrary_next_state_to_reconcile_idle(
        spec, controller_id, vrs.object_ref(),
        at_step_closure(VReplicaSetRecStepView::AfterCreatePod(0)),
        state_after_create_zero
    );

    // Combine: (AfterCreatePod(0) | Error) ~> idle
    // Precompute predicates outside macro to avoid nat literal issues in macro context
    let create_rank_0 = lift_state(after_create_pod_rank(controller_id, vrs, 0));
    let create_step_0 = lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(0)));
    // Order matters: after_create_pod_rank(0) = AfterCreatePod(0) || Error
    or_leads_to_combine_and_equality!(
        spec,
        create_rank_0,
        create_step_0,
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error));
        lift_state(reconcile_idle)
    );

    // --- AfterDeletePod(0) ~> idle ---
    let state_after_delete_zero = |s_marshalled: ReconcileLocalState| {
        let s = VReplicaSetReconcileState::unmarshal(s_marshalled).unwrap();
        ||| s.reconcile_step == VReplicaSetRecStepView::AfterUpdateVRSStatus
        ||| s.reconcile_step == VReplicaSetRecStepView::Error
    };

    // Get `always(pending_req_in_flight_or_resp_in_flight at AfterDeletePod(0))` from lemma
    lemma_from_pending_req_in_flight_or_resp_in_flight_at_all_delete_to_delete_n(
        spec, vrs, cluster, controller_id, 0
    );

    // Prove transition property: from AfterDeletePod(0), always goes to state_after_delete_zero
    assert forall |input_cr, resp_o, s: ReconcileLocalState|
        at_step_closure(VReplicaSetRecStepView::AfterDeletePod(0))(s)
        implies state_after_delete_zero((cluster.reconcile_model(controller_id).transition)(input_cr, resp_o, s).0) by {
        let s_um = VReplicaSetReconcileState::unmarshal(s)->Ok_0;
        let cr_um = VReplicaSetView::unmarshal(input_cr)->Ok_0;
        let (s_prime_um, _) = reconcile_core(cr_um, None, s_um); // diff=0 case: Error or AfterUpdateVRSStatus
    };

    // AfterDeletePod(0) ~> AfterUpdateVRSStatus | Error ~> idle
    cluster.lemma_from_some_state_to_arbitrary_next_state_to_reconcile_idle(
        spec, controller_id, vrs.object_ref(),
        at_step_closure(VReplicaSetRecStepView::AfterDeletePod(0)),
        state_after_delete_zero
    );

    // Combine: (AfterDeletePod(0) | Error) ~> idle
    let delete_rank_0 = lift_state(after_delete_pod_rank(controller_id, vrs, 0));
    let delete_step_0 = lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(0)));
    // Order matters: after_delete_pod_rank(0) = AfterDeletePod(0) || Error
    or_leads_to_combine_and_equality!(
        spec,
        delete_rank_0,
        delete_step_0,
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error));
        lift_state(reconcile_idle)
    );
}

pub proof fn lemma_from_after_create_pod_rank_n_to_create_pod_rank_n_minus_1(
    spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int, n: nat
)
    requires
        n > 0,
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        spec.entails(tla_forall(|i| cluster.api_server_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.builtin_controllers_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.external_next().weak_fairness((controller_id, i)))),
        spec.entails(tla_forall(|i| cluster.schedule_controller_reconcile().weak_fairness((controller_id, i)))),
        spec.entails(always(lift_state(Cluster::there_is_no_request_msg_to_external_from_controller(controller_id)))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
        spec.entails(always(lift_state(Cluster::crash_disabled(controller_id)))),
        spec.entails(always(lift_state(Cluster::req_drop_disabled()))),
        spec.entails(always(lift_state(Cluster::pod_monkey_disabled()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_unique_id()))),
        spec.entails(always(lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()))),
        spec.entails(always(lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()))),
        spec.entails(always(lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()))),
        spec.entails(always(lift_state(Cluster::cr_objects_in_reconcile_satisfy_state_validation::<VReplicaSetView>(controller_id)))),
        spec.entails(always(lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref())))),
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                unwrap_local_state_closure(
                    |s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod
                )
            )))),
    ensures
        spec.entails(lift_state(after_create_pod_rank(controller_id, vrs, n))
            .leads_to(lift_state(after_create_pod_rank(controller_id, vrs, (n - 1) as nat)))),
{
    VReplicaSetReconcileState::marshal_preserves_integrity();
    let reconcile_idle = |s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref());
    let n_minus_1 = (n - 1) as nat;

    // Error ~> after_create_pod_rank(n-1): since Error ∈ after_create_pod_rank(n-1), use entails_implies_leads_to
    entails_implies_leads_to(
        spec,
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error)),
        lift_state(after_create_pod_rank(controller_id, vrs, n_minus_1))
    );

    // AfterCreatePod(n) ~> after_create_pod_rank(n-1):
    // next state: AfterCreatePod(n-1) | Error (since n > 0)
    let state_after_create_n = |s_marshalled: ReconcileLocalState| {
        let s = VReplicaSetReconcileState::unmarshal(s_marshalled).unwrap();
        ||| s.reconcile_step == VReplicaSetRecStepView::AfterCreatePod(n_minus_1)
        ||| s.reconcile_step == VReplicaSetRecStepView::Error
    };

    // Get `always(pending_req_in_flight_or_resp_in_flight at AfterCreatePod(n))` from lemma
    lemma_from_pending_req_in_flight_or_resp_in_flight_at_all_create_to_create_n(
        spec, vrs, cluster, controller_id, n
    );

    // Prove at_expected_reconcile_states(state_after_create_n) ~> after_create_pod_rank(n-1)
    // Because state_after_create_n = AfterCreatePod(n-1) | Error, and both ⊆ after_create_pod_rank(n-1)
    assert(lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_create_n))
        .entails(lift_state(after_create_pod_rank(controller_id, vrs, n_minus_1))));
    entails_implies_leads_to(
        spec,
        lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_create_n)),
        lift_state(after_create_pod_rank(controller_id, vrs, n_minus_1))
    );

    // AfterCreatePod(n) ~> state_after_create_n ~> after_create_pod_rank(n-1)
    cluster.lemma_from_some_state_to_arbitrary_next_state(
        spec, controller_id, vrs.object_ref(),
        at_step_closure(VReplicaSetRecStepView::AfterCreatePod(n)),
        state_after_create_n
    );

    leads_to_trans_n!(
        spec,
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n))),
        lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_create_n)),
        lift_state(after_create_pod_rank(controller_id, vrs, n_minus_1))
    );

    // Combine: (AfterCreatePod(n) | Error) ~> after_create_pod_rank(n-1)
    or_leads_to_combine_and_equality!(
        spec,
        lift_state(after_create_pod_rank(controller_id, vrs, n)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n)));
        lift_state(after_create_pod_rank(controller_id, vrs, n_minus_1))
    );
}

pub proof fn lemma_from_after_delete_pod_rank_n_to_delete_pod_rank_n_minus_1(
    spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int, n: nat
)
    requires
        n > 0,
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        spec.entails(tla_forall(|i| cluster.api_server_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.builtin_controllers_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.external_next().weak_fairness((controller_id, i)))),
        spec.entails(tla_forall(|i| cluster.schedule_controller_reconcile().weak_fairness((controller_id, i)))),
        spec.entails(always(lift_state(Cluster::there_is_no_request_msg_to_external_from_controller(controller_id)))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
        spec.entails(always(lift_state(Cluster::crash_disabled(controller_id)))),
        spec.entails(always(lift_state(Cluster::req_drop_disabled()))),
        spec.entails(always(lift_state(Cluster::pod_monkey_disabled()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_unique_id()))),
        spec.entails(always(lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()))),
        spec.entails(always(lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()))),
        spec.entails(always(lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()))),
        spec.entails(always(lift_state(Cluster::cr_objects_in_reconcile_satisfy_state_validation::<VReplicaSetView>(controller_id)))),
        spec.entails(always(lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref())))),
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                unwrap_local_state_closure(
                    |s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod
                )
            )))),
    ensures
        spec.entails(lift_state(after_delete_pod_rank(controller_id, vrs, n))
            .leads_to(lift_state(after_delete_pod_rank(controller_id, vrs, (n - 1) as nat)))),
{
    VReplicaSetReconcileState::marshal_preserves_integrity();
    let n_minus_1 = (n - 1) as nat;

    // Error ~> after_delete_pod_rank(n-1): since Error ∈ after_delete_pod_rank(n-1)
    entails_implies_leads_to(
        spec,
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error)),
        lift_state(after_delete_pod_rank(controller_id, vrs, n_minus_1))
    );

    // AfterDeletePod(n) ~> after_delete_pod_rank(n-1):
    let state_after_delete_n = |s_marshalled: ReconcileLocalState| {
        let s = VReplicaSetReconcileState::unmarshal(s_marshalled).unwrap();
        ||| s.reconcile_step == VReplicaSetRecStepView::AfterDeletePod(n_minus_1)
        ||| s.reconcile_step == VReplicaSetRecStepView::Error
    };

    // Get `always(pending_req_in_flight_or_resp_in_flight at AfterDeletePod(n))` from lemma
    lemma_from_pending_req_in_flight_or_resp_in_flight_at_all_delete_to_delete_n(
        spec, vrs, cluster, controller_id, n
    );

    // Prove at_expected_reconcile_states(state_after_delete_n) ~> after_delete_pod_rank(n-1)
    assert(lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_delete_n))
        .entails(lift_state(after_delete_pod_rank(controller_id, vrs, n_minus_1))));
    entails_implies_leads_to(
        spec,
        lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_delete_n)),
        lift_state(after_delete_pod_rank(controller_id, vrs, n_minus_1))
    );

    // AfterDeletePod(n) ~> state_after_delete_n ~> after_delete_pod_rank(n-1)
    cluster.lemma_from_some_state_to_arbitrary_next_state(
        spec, controller_id, vrs.object_ref(),
        at_step_closure(VReplicaSetRecStepView::AfterDeletePod(n)),
        state_after_delete_n
    );

    leads_to_trans_n!(
        spec,
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n))),
        lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_delete_n)),
        lift_state(after_delete_pod_rank(controller_id, vrs, n_minus_1))
    );

    // Combine: (AfterDeletePod(n) | Error) ~> after_delete_pod_rank(n-1)
    or_leads_to_combine_and_equality!(
        spec,
        lift_state(after_delete_pod_rank(controller_id, vrs, n)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error)),
        lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n)));
        lift_state(after_delete_pod_rank(controller_id, vrs, n_minus_1))
    );
}

pub proof fn lemma_from_after_list_pods_to_reconcile_idle(
    spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int
)
    requires
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        spec.entails(tla_forall(|i| cluster.api_server_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.builtin_controllers_next().weak_fairness(i))),
        spec.entails(tla_forall(|i| cluster.external_next().weak_fairness((controller_id, i)))),
        spec.entails(tla_forall(|i| cluster.schedule_controller_reconcile().weak_fairness((controller_id, i)))),
        spec.entails(always(lift_state(Cluster::there_is_no_request_msg_to_external_from_controller(controller_id)))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
        spec.entails(always(lift_state(Cluster::crash_disabled(controller_id)))),
        spec.entails(always(lift_state(Cluster::req_drop_disabled()))),
        spec.entails(always(lift_state(Cluster::pod_monkey_disabled()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_unique_id()))),
        spec.entails(always(lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()))),
        spec.entails(always(lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()))),
        spec.entails(always(lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()))),
        spec.entails(always(lift_state(Cluster::cr_objects_in_reconcile_satisfy_state_validation::<VReplicaSetView>(controller_id)))),
        spec.entails(always(lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref())))),
        // Make sure there is a message in flight, so we can progress to the next state.
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::AfterListPods)
            )))),
        // Once we get to "after create" or "after delete", we can reach reconcile_idle.
        forall |n: nat| #![auto]
            spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n)))
                .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
        forall |n: nat| #![auto]
            spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n)))
                .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterUpdateVRSStatus))
            .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Done))
            .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error))
            .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
    ensures
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterListPods))
            .leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
{
    VReplicaSetReconcileState::marshal_preserves_integrity();
    let reconcile_idle = |s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref());

    // Collect leads_to for tla_exists of AfterCreatePod(n) and AfterDeletePod(n)
    assert forall |n: nat| #![auto]
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n)))
            .leads_to(lift_state(reconcile_idle))) by {
        // Already given as a precondition
    }

    assert forall |n: nat| #![auto]
        spec.entails(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n)))
            .leads_to(lift_state(reconcile_idle))) by {
        // Already given as a precondition
    }

    // Use leads_to_exists_intro to get: (∃n, AfterCreatePod(n)) ~> idle
    leads_to_exists_intro(
        spec,
        |n: nat| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n))),
        lift_state(reconcile_idle)
    );

    // Use leads_to_exists_intro to get: (∃n, AfterDeletePod(n)) ~> idle
    leads_to_exists_intro(
        spec,
        |n: nat| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n))),
        lift_state(reconcile_idle)
    );

    // The next state from AfterListPods: AfterCreatePod(k) | AfterDeletePod(k) | AfterUpdateVRSStatus | Error
    let state_after_list_pods = |s_marshalled: ReconcileLocalState| {
        let s = VReplicaSetReconcileState::unmarshal(s_marshalled).unwrap();
        ||| s.reconcile_step is AfterCreatePod
        ||| s.reconcile_step is AfterDeletePod
        ||| s.reconcile_step == VReplicaSetRecStepView::AfterUpdateVRSStatus
        ||| s.reconcile_step == VReplicaSetRecStepView::Error
    };

    // Prove at_expected_reconcile_states(state_after_list_pods) ~> reconcile_idle
    // This requires splitting into cases
    assert(spec.entails(lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_list_pods))
        .leads_to(lift_state(reconcile_idle)))) by {
        // When in state_after_list_pods, we are in one of:
        //   AfterCreatePod(n) | AfterDeletePod(n) | AfterUpdateVRSStatus | Error
        // For AfterCreatePod(n): tla_exists n, so we need to relate to tla_exists
        // For AfterDeletePod(n): similar

        // Build: at_expected_reconcile_states(state_after_list_pods) ~> tla_exists(AfterCreatePod(n)) ∨ tla_exists(AfterDeletePod(n)) ∨ AfterUpdateVRSStatus ∨ Error
        let create_tla: TempPred<ClusterState> = tla_exists(|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n))));
        let delete_tla: TempPred<ClusterState> = tla_exists(|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n))));
        let combined = create_tla
            .or(delete_tla)
            .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterUpdateVRSStatus)))
            .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error)));

        // All parts of combined lead to reconcile_idle
        or_leads_to_combine_and_equality!(
            spec,
            combined,
            create_tla,
            delete_tla,
            lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterUpdateVRSStatus)),
            lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error));
            lift_state(reconcile_idle)
        );

        // at_expected_reconcile_states(state_after_list_pods) implies combined
        // Need explicit witness introduction for tla_exists
        assert forall |ex| #![auto]
            lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_list_pods)).satisfied_by(ex)
            implies combined.satisfied_by(ex) by {
            let s = ex.head();
            let local_s = VReplicaSetReconcileState::unmarshal(s.ongoing_reconciles(controller_id)[vrs.object_ref()].local_state).unwrap();
            let step = local_s.reconcile_step;
            match step {
                VReplicaSetRecStepView::AfterCreatePod(k) => {
                    assert((|n: nat| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n))))(k).satisfied_by(ex));
                    assert(tla_exists(|n: nat| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n)))).satisfied_by(ex));
                },
                VReplicaSetRecStepView::AfterDeletePod(k) => {
                    assert((|n: nat| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n))))(k).satisfied_by(ex));
                    assert(tla_exists(|n: nat| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n)))).satisfied_by(ex));
                },
                _ => {},
            }
        }

        assert(lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_list_pods)).entails(combined));
        entails_implies_leads_to(
            spec,
            lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_list_pods)),
            combined
        );

        leads_to_trans_n!(
            spec,
            lift_state(Cluster::at_expected_reconcile_states(controller_id, vrs.object_ref(), state_after_list_pods)),
            combined,
            lift_state(reconcile_idle)
        );
    }

    // Prove transition property: from AfterListPods, always goes to state_after_list_pods
    VReplicaSetView::marshal_preserves_integrity();
    VReplicaSetReconcileState::marshal_preserves_integrity();
    assert(cluster.controller_models[controller_id] == vrs_controller_model());
    assert forall |input_cr, resp_o, s: ReconcileLocalState|
        at_step_closure(VReplicaSetRecStepView::AfterListPods)(s)
        implies state_after_list_pods((cluster.reconcile_model(controller_id).transition)(input_cr, resp_o, s).0) by {
        let s_um = VReplicaSetReconcileState::unmarshal(s)->Ok_0;
        let cr_um = VReplicaSetView::unmarshal(input_cr)->Ok_0;
        let (s_prime_um, _) = reconcile_core(cr_um, None, s_um); // From AfterListPods: Error, AfterCreatePod, AfterDeletePod, or AfterUpdateVRSStatus
    };

    // AfterListPods ~> state_after_list_pods ~> idle
    cluster.lemma_from_some_state_to_arbitrary_next_state_to_reconcile_idle(
        spec, controller_id, vrs.object_ref(),
        at_step_closure(VReplicaSetRecStepView::AfterListPods),
        state_after_list_pods
    );
}

proof fn lemma_true_equal_to_reconcile_idle_or_at_any_state(vrs: VReplicaSetView, controller_id: int)
    ensures true_pred::<ClusterState>()
                == lift_state(|s: ClusterState| { !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref()) })
                    .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Init)))
                    .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterListPods)))
                    .or(tla_exists(|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n)))))
                    .or(tla_exists(|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n)))))
                    .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterUpdateVRSStatus)))
                    .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Done)))
                    .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error)))
{
    let rhs = lift_state(|s: ClusterState| { !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref()) })
        .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Init)))
        .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterListPods)))
        .or(tla_exists(|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n)))))
        .or(tla_exists(|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n)))))
        .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterUpdateVRSStatus)))
        .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Done)))
        .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error)));
    
    assert forall |ex| #![auto] true_pred::<ClusterState>().satisfied_by(ex) implies rhs.satisfied_by(ex) by {
        let s = ex.head();
        if s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref()) {
            let state = VReplicaSetReconcileState::unmarshal(s.ongoing_reconciles(controller_id)[vrs.object_ref()].local_state).unwrap();
            let step = state.reconcile_step;
            match step {
                VReplicaSetRecStepView::AfterCreatePod(n) => {
                    // Introduce tla_exists with n as witness.
                    assert((|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n))))(n).satisfied_by(ex));
                    assert(tla_exists(|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n)))).satisfied_by(ex));
                },
                VReplicaSetRecStepView::AfterDeletePod(n) => {
                    // Introduce tla_exists with n as witness.
                    assert((|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n))))(n).satisfied_by(ex));
                    assert(tla_exists(|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n)))).satisfied_by(ex));
                },
                step => {},
            }
        }
    }

    temp_pred_equality(
        true_pred::<ClusterState>(),
        lift_state(|s: ClusterState| { !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref()) })
            .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Init)))
            .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterListPods)))
            .or(tla_exists(|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterCreatePod(n)))))
            .or(tla_exists(|n| lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterDeletePod(n)))))
            .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::AfterUpdateVRSStatus)))
            .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Done)))
            .or(lift_state(at_step_state_pred(controller_id, vrs, VReplicaSetRecStepView::Error)))
    );
}

pub proof fn lemma_from_pending_req_in_flight_or_resp_in_flight_at_all_create_to_create_n(
    spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int, n: nat
)
    requires
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                unwrap_local_state_closure(
                    |s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod
                )
            )))),
    ensures
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::AfterCreatePod(n))
            )))),
{
    let pre = lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
        controller_id,
        vrs.object_ref(),
        unwrap_local_state_closure(
            |s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod
        )
    ));
    let post = lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
        controller_id,
        vrs.object_ref(),
        at_step_closure(VReplicaSetRecStepView::AfterCreatePod(n))
    ));

    assert forall |ex| #![auto] spec.satisfied_by(ex) && spec.entails(always(pre)) implies always(post).satisfied_by(ex) by {
        assert(forall |ex| #[trigger] spec.implies(always(pre)).satisfied_by(ex));
        assert(forall |ex| spec.implies(always(pre)).satisfied_by(ex) <==> (spec.satisfied_by(ex) ==> #[trigger] always(pre).satisfied_by(ex)));
        assert(always(pre).satisfied_by(ex));

        assert forall |i: nat| #![auto] pre.satisfied_by(ex.suffix(i)) implies post.satisfied_by(ex.suffix(i)) by {
        }
    }
}

pub proof fn lemma_from_pending_req_in_flight_or_resp_in_flight_at_all_delete_to_delete_n(
    spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int, n: nat
)
    requires
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                unwrap_local_state_closure(
                    |s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod
                )
            )))),
    ensures
        spec.entails(always(
            lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
                controller_id,
                vrs.object_ref(),
                at_step_closure(VReplicaSetRecStepView::AfterDeletePod(n))
            )))),
{
    let pre = lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
        controller_id,
        vrs.object_ref(),
        unwrap_local_state_closure(
            |s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod
        )
    ));
    let post = lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(
        controller_id,
        vrs.object_ref(),
        at_step_closure(VReplicaSetRecStepView::AfterDeletePod(n))
    ));

    assert forall |ex| #![auto] spec.satisfied_by(ex) && spec.entails(always(pre)) implies always(post).satisfied_by(ex) by {
        assert(forall |ex| #[trigger] spec.implies(always(pre)).satisfied_by(ex));
        assert(forall |ex| spec.implies(always(pre)).satisfied_by(ex) <==> (spec.satisfied_by(ex) ==> #[trigger] always(pre).satisfied_by(ex)));
        assert(always(pre).satisfied_by(ex));

        assert forall |i: nat| #![auto] pre.satisfied_by(ex.suffix(i)) implies post.satisfied_by(ex.suffix(i)) by {
        }
    }
}

// Havoc function for VReplicaSetView.
uninterp spec fn make_vrs() -> VReplicaSetView;

}
