// Copyright 2022 VMware, Inc.
// SPDX-License-Identifier: MIT
#![allow(unused_imports)]
use crate::kubernetes_api_objects::spec::prelude::*;
use crate::kubernetes_cluster::spec::{
    api_server::state_machine::*, cluster::*, controller::types::*, message::*,
    builtin_controllers::types::*,
};
use crate::reconciler::spec::io::*;
use crate::temporal_logic::{defs::*, rules::*};
use crate::vreplicaset_controller::{
    model::{install::*, reconciler::*},
    proof::{
        guarantee,
        helper_invariants::predicate::*, helper_lemmas, liveness::api_actions::*, predicate::*,
    },
    trusted::{liveness_theorem::*, rely_guarantee::*, spec_types::*, step::*},
};
use crate::vstd_ext::{map_lib::*, seq_lib::*, set_lib::*};
use vstd::{map::*, map_lib::*, multiset::*, prelude::*, seq_lib::*};

verus! {

pub proof fn lemma_eventually_always_no_other_pending_request_interferes_with_vrs_reconcile(
    spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int,
)
    requires
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        spec.entails(tla_forall(|i| cluster.api_server_next().weak_fairness(i))),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        spec.entails(always(lift_state(desired_state_is(vrs)))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
        spec.entails(always(lift_state(Cluster::crash_disabled(controller_id)))),
        spec.entails(always(lift_state(Cluster::req_drop_disabled()))),
        spec.entails(always(lift_state(Cluster::pod_monkey_disabled()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_unique_id()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_lower_id_than_allocator()))),
        spec.entails(always(lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()))),
        spec.entails(always(lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()))),
        spec.entails(always(lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()))),
        spec.entails(always(lift_state(cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id()))),
        spec.entails(always(lift_state(Cluster::each_object_in_etcd_has_at_most_one_controller_owner()))),
        spec.entails(always(lift_state(Cluster::each_object_in_reconcile_has_consistent_key_and_valid_metadata(controller_id)))),
        spec.entails(always(lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref())))),
        spec.entails(always(lift_state(Cluster::cr_objects_in_reconcile_satisfy_state_validation::<VReplicaSetView>(controller_id)))),
        forall |other_id| cluster.controller_models.remove(controller_id).contains_key(other_id)
            ==> spec.entails(always(lift_state(#[trigger] vrs_rely(other_id)))),

        spec.entails(always(lift_state(Cluster::etcd_is_finite()))),
        spec.entails(always(tla_forall(|vrs: VReplicaSetView| lift_state(vrs_reconcile_request_only_interferes_with_itself(controller_id, vrs))))),
        spec.entails(always(lift_state(garbage_collector_does_not_delete_vrs_pods(vrs)))),
        spec.entails(always(lift_state(no_pending_mutation_request_not_from_controller_on_pods()))),
        spec.entails(always(lift_state(every_msg_from_vrs_controller_carries_vrs_key(controller_id)))),
    ensures
        spec.entails(true_pred().leads_to(always(lift_state(no_other_pending_request_interferes_with_vrs_reconcile(vrs, controller_id))))),
{
}

// Havoc function for VReplicaSetView.
uninterp spec fn make_vrs() -> VReplicaSetView;

#[verifier(rlimit(50))]
#[verifier(spinoff_prover)]
pub proof fn lemma_always_vrs_reconcile_request_only_interferes_with_itself(
    spec: TempPred<ClusterState>, 
    cluster: Cluster, 
    controller_id: int,
    vrs: VReplicaSetView
)
    requires
        spec.entails(lift_state(cluster.init())),
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
    ensures
        spec.entails(always(lift_state(vrs_reconcile_request_only_interferes_with_itself(controller_id, vrs))))
{
}

// TODO: Investigate flaky proof.
#[verifier(spinoff_prover)]
pub proof fn lemma_eventually_always_no_pending_interfering_update_request(
    spec: TempPred<ClusterState>, cluster: Cluster, controller_id: int,
)
    requires
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        spec.entails(tla_forall(|i| cluster.api_server_next().weak_fairness(i))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
        spec.entails(always(lift_state(Cluster::crash_disabled(controller_id)))),
        spec.entails(always(lift_state(Cluster::req_drop_disabled()))),
        spec.entails(always(lift_state(Cluster::pod_monkey_disabled()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_unique_id()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_lower_id_than_allocator()))),
        spec.entails(always(lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()))),
        spec.entails(always(lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()))),
        spec.entails(always(lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()))),
        spec.entails(always(lift_state(cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id()))),
        forall |other_id| cluster.controller_models.remove(controller_id).contains_key(other_id)
            ==> spec.entails(always(lift_state(#[trigger] vrs_rely(other_id)))),
    ensures spec.entails(true_pred().leads_to(always(lift_state(no_pending_interfering_update_request())))),
{
}

#[verifier(spinoff_prover)]
pub proof fn lemma_eventually_always_garbage_collector_does_not_delete_vrs_pods(
    spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int,
)
    requires
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        spec.entails(tla_forall(|i| cluster.api_server_next().weak_fairness(i))),
        spec.entails(always(lift_state(desired_state_is(vrs)))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
        spec.entails(always(lift_state(Cluster::crash_disabled(controller_id)))),
        spec.entails(always(lift_state(Cluster::req_drop_disabled()))),
        spec.entails(always(lift_state(Cluster::pod_monkey_disabled()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_unique_id()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_lower_id_than_allocator()))),
        spec.entails(always(lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()))),
        spec.entails(always(lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()))),
        spec.entails(always(lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()))),
        spec.entails(always(lift_state(cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id()))),
        spec.entails(always(lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref())))),
        spec.entails(always(lift_state(no_pending_interfering_update_request()))),
        forall |other_id| cluster.controller_models.remove(controller_id).contains_key(other_id)
            ==> spec.entails(always(lift_state(#[trigger] vrs_rely(other_id)))),
    ensures spec.entails(true_pred().leads_to(always(lift_state(garbage_collector_does_not_delete_vrs_pods(vrs))))),
{
}

pub proof fn lemma_eventually_always_no_pending_mutation_request_not_from_controller_on_pods(
    spec: TempPred<ClusterState>, cluster: Cluster, controller_id: int,
)
    requires
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        spec.entails(tla_forall(|i| cluster.api_server_next().weak_fairness(i))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
        spec.entails(always(lift_state(Cluster::crash_disabled(controller_id)))),
        spec.entails(always(lift_state(Cluster::req_drop_disabled()))),
        spec.entails(always(lift_state(Cluster::pod_monkey_disabled()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_unique_id()))),
        spec.entails(always(lift_state(Cluster::every_in_flight_msg_has_lower_id_than_allocator()))),
        spec.entails(always(lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()))),
        spec.entails(always(lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()))),
        spec.entails(always(lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()))),
        spec.entails(always(lift_state(cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id()))),
        forall |other_id| cluster.controller_models.remove(controller_id).contains_key(other_id)
            ==> spec.entails(always(lift_state(#[trigger] vrs_rely(other_id)))),
    ensures spec.entails(true_pred().leads_to(always(lift_state(no_pending_mutation_request_not_from_controller_on_pods())))),
{
}

pub proof fn lemma_always_every_msg_from_vrs_controller_carries_vrs_key(
    spec: TempPred<ClusterState>, cluster: Cluster, controller_id: int,
)
    requires
        spec.entails(lift_state(cluster.init())),
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
    ensures
        spec.entails(always(lift_state(every_msg_from_vrs_controller_carries_vrs_key(controller_id)))),
{
}

pub proof fn lemma_eventually_always_vrs_in_schedule_has_only_one_owner_ref_and_no_deletion_timestamp(
    spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int
)
requires
    spec.entails(always(lift_action(cluster.next()))),
    spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
    spec.entails(always(lift_state(desired_state_is(vrs)))),
    spec.entails(cluster.schedule_controller_reconcile().weak_fairness((controller_id, vrs.object_ref()))),
    cluster.controller_models.contains_key(controller_id),
    cluster.controller_models[controller_id].reconcile_model.kind == VReplicaSetView::kind(),
ensures
    spec.entails(true_pred().leads_to(always(lift_state(vrs_in_schedule_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id))))),
{
    let p_prime = |s: ClusterState| desired_state_is(vrs)(s);
    let q = vrs_in_schedule_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id);

    let stronger_next = |s: ClusterState, s_prime: ClusterState| {
        &&& cluster.next()(s, s_prime)
        &&& Cluster::there_is_the_controller_state(controller_id)(s)
        &&& desired_state_is(vrs)(s)
        &&& desired_state_is(vrs)(s_prime)
    };
    always_to_always_later(spec, lift_state(desired_state_is(vrs)));
    combine_spec_entails_always_n!(
        spec, lift_action(stronger_next),
        lift_action(cluster.next()),
        lift_state(Cluster::there_is_the_controller_state(controller_id)),
        lift_state(desired_state_is(vrs)),
        later(lift_state(desired_state_is(vrs)))
    );

    cluster.schedule_controller_reconcile().wf1(
        (controller_id, vrs.object_ref()),
        spec,
        stronger_next,
        p_prime,
        q
    );
    leads_to_stable(spec, lift_action(stronger_next), lift_state(p_prime), lift_state(q));

    temp_pred_equality(
        true_pred().and(lift_state(p_prime)),
        lift_state(p_prime)
    );
    pack_conditions_to_spec(spec, lift_state(p_prime), true_pred(), always(lift_state(q)));
    temp_pred_equality(
        lift_state(p_prime),
        lift_state(desired_state_is(vrs))
    );
    simplify_predicate(spec, always(lift_state(p_prime)));
}

pub proof fn lemma_eventually_always_vrs_in_ongoing_reconciles_has_only_one_owner_ref_and_no_deletion_timestamp(
    spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int
)
requires
    spec.entails(always(lift_action(cluster.next()))),
    spec.entails(always(lift_state(desired_state_is(vrs)))),
    spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
    spec.entails(always(lift_state(vrs_in_schedule_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id)))),
    spec.entails(always(lift_state(no_other_pending_request_interferes_with_vrs_reconcile(vrs, controller_id)))),
    spec.entails(true_pred().leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())))),
    cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
ensures
    spec.entails(true_pred().leads_to(always(lift_state(vrs_in_ongoing_reconciles_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id))))),
{
    let reconcile_idle = |s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref());
    let q = vrs_in_ongoing_reconciles_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id);

    let stronger_next = |s: ClusterState, s_prime: ClusterState| {
        &&& cluster.next()(s, s_prime)
        &&& desired_state_is(vrs)(s)
        &&& desired_state_is(vrs)(s_prime)
        &&& Cluster::there_is_the_controller_state(controller_id)(s)
        &&& vrs_in_schedule_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id)(s)
        &&& no_other_pending_request_interferes_with_vrs_reconcile(vrs, controller_id)(s)
    };
    always_to_always_later(spec, lift_state(desired_state_is(vrs)));
    combine_spec_entails_always_n!(
        spec, lift_action(stronger_next),
        lift_action(cluster.next()),
        lift_state(desired_state_is(vrs)),
        later(lift_state(desired_state_is(vrs))),
        lift_state(Cluster::there_is_the_controller_state(controller_id)),
        lift_state(vrs_in_schedule_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id)),
        lift_state(no_other_pending_request_interferes_with_vrs_reconcile(vrs, controller_id))
    );
    leads_to_weaken(
        spec,
        true_pred(), lift_state(reconcile_idle),
        true_pred(), lift_state(q)
    );
    assert forall |s, s_prime| q(s) && #[trigger] stronger_next(s, s_prime) implies q(s_prime) by {
        if s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref()) {}
    }
    leads_to_stable(spec, lift_action(stronger_next), true_pred(), lift_state(q));
}

// TODO: investigate flaky proof.
#[verifier(spinoff_prover)]
pub proof fn lemma_always_there_is_no_request_msg_to_external_from_controller(
    spec: TempPred<ClusterState>, cluster: Cluster, controller_id: int,
)
requires
    spec.entails(lift_state(cluster.init())),
    spec.entails(always(lift_action(cluster.next()))),
    cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
    cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
ensures
    spec.entails(always(lift_state(Cluster::there_is_no_request_msg_to_external_from_controller(controller_id)))),
{
}

pub proof fn lemma_true_leads_to_always_vrs_in_schedule_has_spec_and_uid_as(cluster: Cluster, spec: TempPred<ClusterState>, controller_id: int, vrs: VReplicaSetView)
    requires
        cluster.controller_models.contains_key(controller_id),
        cluster.reconcile_model(controller_id).kind == VReplicaSetView::kind(),
        spec.entails(always(lift_action(cluster.next()))),
        spec.entails(tla_forall(|i| cluster.schedule_controller_reconcile().weak_fairness((controller_id, i)))),
        spec.entails(always(lift_state(desired_state_is(vrs)))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
    ensures spec.entails(true_pred().leads_to(always(lift_state(vrs_in_schedule_has_spec_and_uid_as(controller_id, vrs))))),
{
    VReplicaSetView::object_ref_is_well_formed();

    let stronger_pre = desired_state_is(vrs);
    let post = vrs_in_schedule_has_spec_and_uid_as(controller_id, vrs);
    let input = vrs.object_ref();
    let stronger_next = |s, s_prime| {
        &&& cluster.next()(s, s_prime)
        &&& desired_state_is(vrs)(s_prime)
        &&& Cluster::there_is_the_controller_state(controller_id)(s)
    };
    always_to_always_later(spec, lift_state(desired_state_is(vrs)));
    combine_spec_entails_always_n!(
        spec, lift_action(stronger_next),
        lift_action(cluster.next()),
        later(lift_state(desired_state_is(vrs))),
        lift_state(Cluster::there_is_the_controller_state(controller_id))
    );
    cluster.lemma_pre_leads_to_post_by_schedule_controller_reconcile(spec, controller_id, input, stronger_next, stronger_pre, post);
    temp_pred_equality(true_pred().and(lift_state(desired_state_is(vrs))), lift_state(stronger_pre));
    leads_to_by_borrowing_inv(spec, true_pred(), lift_state(post), lift_state(desired_state_is(vrs)));
    leads_to_stable(spec, lift_action(stronger_next), true_pred(), lift_state(post));
}

#[verifier(rlimit(100))]
#[verifier(spinoff_prover)]
pub proof fn lemma_true_leads_to_always_vrs_in_reconcile_has_spec_and_uid_as(cluster: Cluster, spec: TempPred<ClusterState>, controller_id: int, vrs: VReplicaSetView)
    requires
        cluster.controller_models.contains_key(controller_id),
        cluster.reconcile_model(controller_id).kind == VReplicaSetView::kind(),
        spec.entails(always(lift_action(cluster.next()))),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        spec.entails(tla_forall(|i| cluster.schedule_controller_reconcile().weak_fairness((controller_id, i)))),
        spec.entails(always(lift_state(desired_state_is(vrs)))),
        spec.entails(always(lift_state(vrs_in_schedule_has_spec_and_uid_as(controller_id, vrs)))),
        spec.entails(always(lift_state(Cluster::there_is_the_controller_state(controller_id)))),
        spec.entails(true_pred().leads_to(lift_state(Cluster::reconcile_idle(controller_id, vrs.object_ref())))),
    ensures spec.entails(true_pred().leads_to(always(lift_state(vrs_in_reconcile_has_spec_and_uid_as(controller_id, vrs))))),
{
    VReplicaSetView::object_ref_is_well_formed();

    let stronger_next = |s, s_prime| {
        &&& cluster.next()(s, s_prime)
        &&& vrs_in_schedule_has_spec_and_uid_as(controller_id, vrs)(s)
        &&& Cluster::there_is_the_controller_state(controller_id)(s)
    };
    combine_spec_entails_always_n!(
        spec, lift_action(stronger_next), lift_action(cluster.next()),
        lift_state(vrs_in_schedule_has_spec_and_uid_as(controller_id, vrs)),
        lift_state(Cluster::there_is_the_controller_state(controller_id))
    );
    let not_scheduled_or_reconcile = |s: ClusterState| {
        &&& !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())
        &&& !s.scheduled_reconciles(controller_id).contains_key(vrs.object_ref())
    };
    let scheduled_and_not_reconcile = |s: ClusterState| {
        &&& !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())
        &&& s.scheduled_reconciles(controller_id).contains_key(vrs.object_ref())
    };
    // Here we split the cases by whether s.scheduled_reconciles(controller_id).contains_key(vrs.object_ref()) is true
    assert_by(spec.entails(lift_state(not_scheduled_or_reconcile).leads_to(lift_state(scheduled_and_not_reconcile))), {
        let input = vrs.object_ref();
        let pre = not_scheduled_or_reconcile;
        let post = scheduled_and_not_reconcile;
        let stronger_pre = |s| {
            &&& pre(s)
            &&& desired_state_is(vrs)(s)
        };
        let even_stronger_next = |s, s_prime| {
            &&& stronger_next(s, s_prime)
            &&& desired_state_is(vrs)(s_prime)
        };
        always_to_always_later(spec, lift_state(desired_state_is(vrs)));
        combine_spec_entails_always_n!(
            spec, lift_action(even_stronger_next),
            lift_action(stronger_next),
            later(lift_state(desired_state_is(vrs)))
        );
        cluster.lemma_pre_leads_to_post_by_schedule_controller_reconcile(spec, controller_id, input, even_stronger_next, stronger_pre, post);
        temp_pred_equality(lift_state(pre).and(lift_state(desired_state_is(vrs))), lift_state(stronger_pre));
        leads_to_by_borrowing_inv(spec, lift_state(pre), lift_state(post), lift_state(desired_state_is(vrs)));
    });
    assert_by(spec.entails(lift_state(scheduled_and_not_reconcile).leads_to(lift_state(vrs_in_reconcile_has_spec_and_uid_as(controller_id, vrs)))), {
        let post = vrs_in_reconcile_has_spec_and_uid_as(controller_id, vrs);
        let input = (None, Some(vrs.object_ref()));
        cluster.lemma_pre_leads_to_post_by_controller(spec, controller_id, input, stronger_next, ControllerStep::RunScheduledReconcile, scheduled_and_not_reconcile, post);
    });
    leads_to_trans(spec, lift_state(not_scheduled_or_reconcile), lift_state(scheduled_and_not_reconcile), lift_state(vrs_in_reconcile_has_spec_and_uid_as(controller_id, vrs)));
    let not_reconcile = Cluster::reconcile_idle(controller_id, vrs.object_ref());
    or_leads_to_combine_and_equality!(
        spec, lift_state(not_reconcile), lift_state(scheduled_and_not_reconcile), lift_state(not_scheduled_or_reconcile);
        lift_state(vrs_in_reconcile_has_spec_and_uid_as(controller_id, vrs))
    );
    leads_to_trans(
        spec, true_pred(), lift_state(Cluster::reconcile_idle(controller_id, vrs.object_ref())),
        lift_state(vrs_in_reconcile_has_spec_and_uid_as(controller_id, vrs))
    );
    leads_to_stable(spec, lift_action(stronger_next), true_pred(), lift_state(vrs_in_reconcile_has_spec_and_uid_as(controller_id, vrs)));
}


}
