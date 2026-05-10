#![allow(unused_imports)]
use crate::kubernetes_api_objects::spec::prelude::*;
use crate::kubernetes_cluster::{
    spec::{
        api_server::{state_machine::*, types::*},
        cluster::*,
        controller::types::*,
        message::*,
        esr::*,
    },
    proof::{controller_runtime_liveness::*, network::*},
};

use crate::temporal_logic::{defs::*, rules::*};
use crate::vreplicaset_controller::{
    model::{install::*, reconciler::*},
    trusted::{
        liveness_theorem::*, 
        rely_guarantee::*,
        spec_types::*, 
        step::*
    },
    proof::{helper_invariants::{predicate::*, proof::*}, helper_lemmas::*, liveness::*, predicate::*},
};
use crate::reconciler::spec::io::*;
use vstd::{map::*, map_lib::*, math::*, prelude::*};

verus! {

pub open spec fn assumption_and_invariants_of_all_phases(vrs: VReplicaSetView, cluster: Cluster, controller_id: int) -> TempPred<ClusterState> {
    invariants(vrs, cluster, controller_id)
    .and(always(lift_state(desired_state_is(vrs))))
    .and(invariants_since_phase_i(controller_id, vrs))
    .and(invariants_since_phase_ii(controller_id, vrs))
    .and(invariants_since_phase_iii(vrs, cluster, controller_id))
    .and(invariants_since_phase_iv(vrs, cluster, controller_id))
    .and(invariants_since_phase_v(vrs, cluster, controller_id))
    .and(invariants_since_phase_vi(vrs, cluster, controller_id))
}

pub proof fn assumption_and_invariants_of_all_phases_is_stable(vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    ensures
        valid(stable(assumption_and_invariants_of_all_phases(vrs, cluster, controller_id))),
        valid(stable(invariants(vrs, cluster, controller_id))),
        forall |i: nat| 0 <= i <= 6 ==> valid(stable(#[trigger] spec_before_phase_n(i, vrs, cluster, controller_id))),
{
    reveal_with_fuel(spec_before_phase_n, 7);
    invariants_is_stable(vrs, cluster, controller_id);
    always_p_is_stable(lift_state(desired_state_is(vrs)));
    invariants_since_phase_i_is_stable(controller_id, vrs);
    invariants_since_phase_ii_is_stable(controller_id, vrs);
    invariants_since_phase_iii_is_stable(vrs, cluster, controller_id);
    invariants_since_phase_iv_is_stable(vrs, cluster, controller_id);
    invariants_since_phase_v_is_stable(vrs, cluster, controller_id);
    invariants_since_phase_vi_is_stable(vrs, cluster, controller_id);
    stable_and_n!(
        invariants(vrs, cluster, controller_id),
        always(lift_state(desired_state_is(vrs))),
        invariants_since_phase_i(controller_id, vrs),
        invariants_since_phase_ii(controller_id, vrs),
        invariants_since_phase_iii(vrs, cluster, controller_id),
        invariants_since_phase_iv(vrs, cluster, controller_id),
        invariants_since_phase_v(vrs, cluster, controller_id),
        invariants_since_phase_vi(vrs, cluster, controller_id)
    );
}

pub proof fn stable_spec_and_assumption_and_invariants_of_all_phases_is_stable(vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    requires
        valid(stable(assumption_and_invariants_of_all_phases(vrs, cluster, controller_id))),
        valid(stable(invariants(vrs, cluster, controller_id))),
        forall |i: nat| 0 <= i <= 6 ==> valid(stable(#[trigger] spec_before_phase_n(i, vrs, cluster, controller_id))),
    ensures
        valid(stable(stable_spec(cluster, controller_id))),
        valid(stable(stable_spec(cluster, controller_id).and(assumption_and_invariants_of_all_phases(vrs, cluster, controller_id)))),
        valid(stable(stable_spec(cluster, controller_id).and(invariants(vrs, cluster, controller_id)))),
        forall |i: nat| 0 <= i <= 6 ==> valid(stable(#[trigger] stable_spec(cluster, controller_id).and(spec_before_phase_n(i, vrs, cluster, controller_id)))),
{
    stable_spec_is_stable(cluster, controller_id);
    stable_and_n!(
        stable_spec(cluster, controller_id),
        assumption_and_invariants_of_all_phases(vrs, cluster, controller_id)
    );
    stable_and_n!(
        stable_spec(cluster, controller_id),
        invariants(vrs, cluster, controller_id)
    );
    assert forall |i: nat| 0 <= i <= 6 implies valid(stable(#[trigger] stable_spec(cluster, controller_id).and(spec_before_phase_n(i, vrs, cluster, controller_id)))) by {
        stable_and_temp::<ClusterState>(
            stable_spec(cluster, controller_id),
            spec_before_phase_n(i, vrs, cluster, controller_id)
        );
    }
}

pub open spec fn invariants_since_phase_n(n: nat, vrs: VReplicaSetView, cluster: Cluster, controller_id: int) -> TempPred<ClusterState> {
    if n == 0 {
        invariants(vrs, cluster, controller_id)
        .and(always(lift_state(desired_state_is(vrs))))
    } else if n == 1 {
        invariants_since_phase_i(controller_id, vrs)
    } else if n == 2 {
        invariants_since_phase_ii(controller_id, vrs)
    } else if n == 3 {
        invariants_since_phase_iii(vrs, cluster, controller_id)
    } else if n == 4 {
        invariants_since_phase_iv(vrs, cluster, controller_id)
    } else if n == 5 {
        invariants_since_phase_v(vrs, cluster, controller_id)
    } else if n == 6 {
        invariants_since_phase_vi(vrs, cluster, controller_id)
    } else {
        true_pred()
    }
}

pub open spec fn spec_before_phase_n(n: nat, vrs: VReplicaSetView, cluster: Cluster, controller_id: int) -> TempPred<ClusterState>
    decreases n,
{
    if n == 1 {
        invariants(vrs, cluster, controller_id).and(always(lift_state(desired_state_is(vrs))))
    } else if 2 <= n <= 7 {
        spec_before_phase_n((n-1) as nat, vrs, cluster, controller_id).and(invariants_since_phase_n((n-1) as nat, vrs, cluster, controller_id))
    } else {
        true_pred()
    }
}

pub open spec fn invariants_since_phase_i(controller_id: int, vrs: VReplicaSetView) -> TempPred<ClusterState> {
    always(lift_state(Cluster::crash_disabled(controller_id)))
    .and(always(lift_state(Cluster::req_drop_disabled())))
    .and(always(lift_state(Cluster::pod_monkey_disabled())))
    .and(always(lift_state(vrs_in_schedule_has_spec_and_uid_as(controller_id, vrs))))
}

pub proof fn invariants_since_phase_i_is_stable(controller_id: int, vrs: VReplicaSetView)
    ensures valid(stable(invariants_since_phase_i(controller_id, vrs))),
{
    stable_and_always_n!(
        lift_state(Cluster::crash_disabled(controller_id)),
        lift_state(Cluster::req_drop_disabled()),
        lift_state(Cluster::pod_monkey_disabled()),
        lift_state(vrs_in_schedule_has_spec_and_uid_as(controller_id, vrs))
    );
}

pub open spec fn invariants_since_phase_ii(controller_id: int, vrs: VReplicaSetView) -> TempPred<ClusterState>
{
    always(lift_state(vrs_in_reconcile_has_spec_and_uid_as(controller_id, vrs)))
    .and(always(lift_state(vrs_in_schedule_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id))))
    .and(always(lift_state(Cluster::pending_req_in_flight_xor_resp_in_flight_if_has_pending_req_msg(controller_id, vrs.object_ref()))))
}

pub proof fn invariants_since_phase_ii_is_stable(controller_id: int, vrs: VReplicaSetView)
    ensures valid(stable(invariants_since_phase_ii(controller_id, vrs))),
{
    stable_and_always_n!(
        lift_state(vrs_in_reconcile_has_spec_and_uid_as(controller_id, vrs)),
        lift_state(vrs_in_schedule_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id)),
        lift_state(Cluster::pending_req_in_flight_xor_resp_in_flight_if_has_pending_req_msg(controller_id, vrs.object_ref()))
    );
}

pub open spec fn invariants_since_phase_iii(vrs: VReplicaSetView, cluster: Cluster, controller_id: int) -> TempPred<ClusterState>
{
    always(lift_state(no_pending_interfering_update_request()))
    .and(always(lift_state(no_pending_mutation_request_not_from_controller_on_pods())))
    .and(always(lift_state(Cluster::every_msg_from_key_is_pending_req_msg_of(controller_id, vrs.object_ref()))))
}

pub proof fn invariants_since_phase_iii_is_stable(vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    ensures valid(stable(invariants_since_phase_iii(vrs, cluster, controller_id))),
{
    stable_and_always_n!(
        lift_state(no_pending_interfering_update_request()),
        lift_state(no_pending_mutation_request_not_from_controller_on_pods()),
        lift_state(Cluster::every_msg_from_key_is_pending_req_msg_of(controller_id, vrs.object_ref()))
    );
}

pub open spec fn invariants_since_phase_iv(vrs: VReplicaSetView, cluster: Cluster, controller_id: int) -> TempPred<ClusterState>
{
    always(lift_state(garbage_collector_does_not_delete_vrs_pods(vrs)))
}

pub proof fn invariants_since_phase_iv_is_stable(vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    ensures valid(stable(invariants_since_phase_iv(vrs, cluster, controller_id))),
{
    always_p_is_stable(lift_state(garbage_collector_does_not_delete_vrs_pods(vrs)));
}

pub open spec fn invariants_since_phase_v(vrs: VReplicaSetView, cluster: Cluster, controller_id: int) -> TempPred<ClusterState>
{
    always(lift_state(no_other_pending_request_interferes_with_vrs_reconcile(vrs, controller_id)))
}

pub proof fn invariants_since_phase_v_is_stable(vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    ensures valid(stable(invariants_since_phase_v(vrs, cluster, controller_id))),
{
    always_p_is_stable(lift_state(no_other_pending_request_interferes_with_vrs_reconcile(vrs, controller_id)));
}

pub open spec fn invariants_since_phase_vi(vrs: VReplicaSetView, cluster: Cluster, controller_id: int) -> TempPred<ClusterState>
{
    always(lift_state(vrs_in_ongoing_reconciles_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id)))
}

pub proof fn invariants_since_phase_vi_is_stable(vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    ensures valid(stable(invariants_since_phase_vi(vrs, cluster, controller_id))),
{
    always_p_is_stable(lift_state(vrs_in_ongoing_reconciles_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id)));
}

pub proof fn spec_of_previous_phases_entails_eventually_new_invariants(provided_spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int, i: nat)
    requires
        1 <= i <= 6,
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        forall |other_id| cluster.controller_models.remove(controller_id).contains_key(other_id)
            ==> provided_spec.entails(always(lift_state(#[trigger] vrs_rely(other_id)))),
    ensures provided_spec.and(spec_before_phase_n(i, vrs, cluster, controller_id)).entails(true_pred().leads_to(invariants_since_phase_n(i, vrs, cluster, controller_id))),
{
    let spec = provided_spec.and(spec_before_phase_n(i, vrs, cluster, controller_id));
    reveal_with_fuel(spec_before_phase_n, 7);
    assert forall |other_id| cluster.controller_models.remove(controller_id).contains_key(other_id)
        implies spec.entails(always(lift_state(#[trigger] vrs_rely(other_id)))) by {
        entails_and_different_temp(
            provided_spec,
            spec_before_phase_n(i, vrs, cluster, controller_id),
            always(lift_state(vrs_rely(other_id))),
            true_pred()
        );
        temp_pred_equality(
            always(lift_state(vrs_rely(other_id))).and(true_pred()),
            always(lift_state(vrs_rely(other_id)))
        );
    }
    // Extract specific-instance invariants from tla_forall
    let key = vrs.object_ref();
    always_tla_forall_apply(spec, |v: VReplicaSetView| lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, v.object_ref())), vrs);
    always_tla_forall_apply(spec, |v: VReplicaSetView| lift_state(Cluster::no_pending_req_msg_at_reconcile_state(controller_id, v.object_ref(), at_step_closure(VReplicaSetRecStepView::Init))), vrs);
    always_tla_forall_apply(spec, |v: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, v.object_ref(), at_step_closure(VReplicaSetRecStepView::AfterListPods))), vrs);
    always_tla_forall_apply(spec, |v: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, v.object_ref(), unwrap_local_state_closure(|s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod))), vrs);
    always_tla_forall_apply(spec, |v: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, v.object_ref(), unwrap_local_state_closure(|s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod))), vrs);
    always_tla_forall_apply(spec, |v: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, v.object_ref(), at_step_closure(VReplicaSetRecStepView::AfterUpdateVRSStatus))), vrs);
    use_tla_forall(spec, |input| cluster.disable_crash().weak_fairness(input), controller_id);
    if i == 1 {
        cluster.lemma_true_leads_to_crash_always_disabled(spec, controller_id);
        cluster.lemma_true_leads_to_req_drop_always_disabled(spec);
        cluster.lemma_true_leads_to_pod_monkey_always_disabled(spec);
        lemma_true_leads_to_always_vrs_in_schedule_has_spec_and_uid_as(cluster, spec, controller_id, vrs);
        leads_to_always_combine_n!(
            spec, true_pred(),
            lift_state(Cluster::crash_disabled(controller_id)),
            lift_state(Cluster::req_drop_disabled()),
            lift_state(Cluster::pod_monkey_disabled()),
            lift_state(vrs_in_schedule_has_spec_and_uid_as(controller_id, vrs))
        );
    } else if i == 2 {
        terminate::reconcile_eventually_terminates_on_vrs_object(spec, vrs, cluster, controller_id);
        lemma_true_leads_to_always_vrs_in_reconcile_has_spec_and_uid_as(cluster, spec, controller_id, vrs);
        lemma_eventually_always_vrs_in_schedule_has_only_one_owner_ref_and_no_deletion_timestamp(spec, vrs, cluster, controller_id);
        cluster.lemma_true_leads_to_always_pending_req_in_flight_xor_resp_in_flight_if_has_pending_req_msg(spec, controller_id, vrs.object_ref());
        leads_to_always_combine_n!(
            spec, true_pred(),
            lift_state(vrs_in_reconcile_has_spec_and_uid_as(controller_id, vrs)),
            lift_state(vrs_in_schedule_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id)),
            lift_state(Cluster::pending_req_in_flight_xor_resp_in_flight_if_has_pending_req_msg(controller_id, vrs.object_ref()))
        );
    } else if i == 3 {
        lemma_eventually_always_no_pending_interfering_update_request(spec, cluster, controller_id);
        lemma_eventually_always_no_pending_mutation_request_not_from_controller_on_pods(spec, cluster, controller_id);
        cluster.lemma_true_leads_to_always_every_msg_from_key_is_pending_req_msg_of(spec, controller_id, vrs.object_ref());
        leads_to_always_combine_n!(
            spec, true_pred(),
            lift_state(no_pending_interfering_update_request()),
            lift_state(no_pending_mutation_request_not_from_controller_on_pods()),
            lift_state(Cluster::every_msg_from_key_is_pending_req_msg_of(controller_id, vrs.object_ref()))
        );
    } else if i == 4 {
        lemma_eventually_always_garbage_collector_does_not_delete_vrs_pods(spec, vrs, cluster, controller_id);
    } else if i == 5 {
        lemma_eventually_always_no_other_pending_request_interferes_with_vrs_reconcile(spec, vrs, cluster, controller_id);
    } else if i == 6 {
        terminate::reconcile_eventually_terminates_on_vrs_object(spec, vrs, cluster, controller_id);
        lemma_eventually_always_vrs_in_ongoing_reconciles_has_only_one_owner_ref_and_no_deletion_timestamp(spec, vrs, cluster, controller_id);
    }
}

pub open spec fn stable_spec(cluster: Cluster, controller_id: int) -> TempPred<ClusterState> {
    next_with_wf(cluster, controller_id)
    .and(always(lifted_vrs_rely_condition(cluster, controller_id)))
}

pub proof fn stable_spec_is_stable(cluster: Cluster, controller_id: int)
    ensures valid(stable(stable_spec(cluster, controller_id))),
{
    next_with_wf_is_stable(cluster, controller_id);
    always_p_is_stable(lifted_vrs_rely_condition(cluster, controller_id));
    stable_and_n!(
        next_with_wf(cluster, controller_id),
        always(lifted_vrs_rely_condition(cluster, controller_id))
    );
}

pub proof fn spec_and_invariants_entails_stable_spec_and_invariants(spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    requires
        spec.entails(lift_state(cluster.init())),
        spec.entails(next_with_wf(cluster, controller_id)),
        forall |other_id| cluster.controller_models.remove(controller_id).contains_key(other_id)
            ==> spec.entails(always(lift_state(#[trigger] vrs_rely(other_id)))),
    ensures
        spec.and(derived_invariants_since_beginning(vrs, cluster, controller_id))
            .entails(stable_spec(cluster, controller_id).and(invariants(vrs, cluster, controller_id))),
{
    vrs_rely_condition_equivalent_to_lifted_vrs_rely_condition(spec, cluster, controller_id);
    // spec entails always(lifted_vrs_rely_condition) from the equiv
    // spec entails next_with_wf from requires
    // Together: spec entails stable_spec
    entails_and_n!(
        spec,
        next_with_wf(cluster, controller_id),
        always(lifted_vrs_rely_condition(cluster, controller_id))
    );
    // now spec entails stable_spec
    assert forall |ex| spec.and(derived_invariants_since_beginning(vrs, cluster, controller_id)).satisfied_by(ex)
        implies (stable_spec(cluster, controller_id).and(invariants(vrs, cluster, controller_id))).satisfied_by(ex) by {
        assert(spec.satisfied_by(ex));
        assert(valid(spec.implies(stable_spec(cluster, controller_id))));
        assert(spec.implies(stable_spec(cluster, controller_id)).satisfied_by(ex));
        assert(stable_spec(cluster, controller_id).satisfied_by(ex));
        assert(next_with_wf(cluster, controller_id).satisfied_by(ex));
        assert(derived_invariants_since_beginning(vrs, cluster, controller_id).satisfied_by(ex));
    }
}

pub open spec fn next_with_wf(cluster: Cluster, controller_id: int) -> TempPred<ClusterState> {
    always(lift_action(cluster.next()))
    .and(tla_forall(|input| cluster.api_server_next().weak_fairness(input)))
    .and(tla_forall(|input| cluster.builtin_controllers_next().weak_fairness(input)))
    .and(tla_forall(|input: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, input.0, input.1))))
    .and(tla_forall(|input| cluster.schedule_controller_reconcile().weak_fairness((controller_id, input))))
    .and(tla_forall(|input| cluster.disable_crash().weak_fairness(input)))
    .and(tla_forall(|input| cluster.external_next().weak_fairness((controller_id, input))))
    .and(cluster.disable_req_drop().weak_fairness(()))
    .and(cluster.disable_pod_monkey().weak_fairness(()))
}

pub proof fn next_with_wf_is_stable(cluster: Cluster, controller_id: int)
    ensures valid(stable(next_with_wf(cluster, controller_id))),
{
    always_p_is_stable(lift_action(cluster.next()));
    Cluster::tla_forall_action_weak_fairness_is_stable(cluster.api_server_next());
    Cluster::tla_forall_action_weak_fairness_is_stable(cluster.builtin_controllers_next());
    cluster.tla_forall_controller_next_weak_fairness_is_stable(controller_id);
    cluster.tla_forall_schedule_controller_reconcile_weak_fairness_is_stable(controller_id);
    Cluster::tla_forall_action_weak_fairness_is_stable(cluster.disable_crash());
    cluster.tla_forall_external_next_weak_fairness_is_stable(controller_id);
    Cluster::action_weak_fairness_is_stable(cluster.disable_req_drop());
    Cluster::action_weak_fairness_is_stable(cluster.disable_pod_monkey());
    stable_and_n!(
        always(lift_action(cluster.next())),
        tla_forall(|input| cluster.api_server_next().weak_fairness(input)),
        tla_forall(|input| cluster.builtin_controllers_next().weak_fairness(input)),
        tla_forall(|input: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, input.0, input.1))),
        tla_forall(|input| cluster.schedule_controller_reconcile().weak_fairness((controller_id, input))),
        tla_forall(|input| cluster.disable_crash().weak_fairness(input)),
        tla_forall(|input| cluster.external_next().weak_fairness((controller_id, input))),
        cluster.disable_req_drop().weak_fairness(()),
        cluster.disable_pod_monkey().weak_fairness(())
    );
}

// This predicate combines all the possible actions (next), weak fairness and invariants that hold throughout the execution.
// We name it invariants here because these predicates are never violated, thus they can all be seen as some kind of invariants.
//
// The final goal of our proof is to show init /\ invariants |= []desired_state_is(vrs) ~> []current_state_matches(vrs).
// init /\ invariants is equivalent to init /\ next /\ weak_fairness, so we get cluster_spec() |= []desired_state_is(vrs) ~> []current_state_matches(vrs).
pub open spec fn invariants(vrs: VReplicaSetView, cluster: Cluster, controller_id: int) -> TempPred<ClusterState> {
    next_with_wf(cluster, controller_id).and(derived_invariants_since_beginning(vrs, cluster, controller_id))
}

pub proof fn invariants_is_stable(vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    ensures valid(stable(invariants(vrs, cluster, controller_id))),
{
    next_with_wf_is_stable(cluster, controller_id);
    derived_invariants_since_beginning_is_stable(vrs, cluster, controller_id);
    stable_and_n!(
        next_with_wf(cluster, controller_id),
        derived_invariants_since_beginning(vrs, cluster, controller_id)
    );
}

pub open spec fn derived_invariants_since_beginning(vrs: VReplicaSetView, cluster: Cluster, controller_id: int) -> TempPred<ClusterState>
{
    always(lift_state(Cluster::every_in_flight_msg_has_unique_id()))
    .and(always(lift_state(Cluster::every_in_flight_msg_has_lower_id_than_allocator())))
    .and(always(lift_state(Cluster::every_in_flight_req_msg_has_different_id_from_pending_req_msg_of_every_ongoing_reconcile(controller_id))))
    .and(always(lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed())))
    .and(always(lift_state(cluster.each_builtin_object_in_etcd_is_well_formed())))
    .and(always(lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>())))
    .and(always(lift_state(Cluster::cr_objects_in_reconcile_satisfy_state_validation::<VReplicaSetView>(controller_id))))
    .and(always(lift_state(cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id())))
    .and(always(lift_state(Cluster::every_in_flight_msg_has_no_replicas_and_has_unique_id())))
    .and(always(lift_state(Cluster::each_object_in_etcd_has_at_most_one_controller_owner())))
    .and(always(lift_state(Cluster::cr_objects_in_schedule_satisfy_state_validation::<VReplicaSetView>(controller_id))))
    .and(always(lift_state(Cluster::each_scheduled_object_has_consistent_key_and_valid_metadata(controller_id))))
    .and(always(lift_state(Cluster::each_object_in_reconcile_has_consistent_key_and_valid_metadata(controller_id))))
    .and(always(lift_state(Cluster::every_ongoing_reconcile_has_lower_id_than_allocator(controller_id))))
    .and(always(lift_state(Cluster::ongoing_reconciles_is_finite(controller_id))))
    .and(always(lift_state(Cluster::cr_objects_in_reconcile_have_correct_kind::<VReplicaSetView>(controller_id))))
    .and(always(lift_state(Cluster::etcd_is_finite())))
    .and(always(tla_forall(|vrs: VReplicaSetView| lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref())))))
    .and(always(lift_state(Cluster::there_is_the_controller_state(controller_id))))
    .and(always(lift_state(Cluster::there_is_no_request_msg_to_external_from_controller(controller_id))))
    .and(always(lift_state(Cluster::cr_states_are_unmarshallable::<VReplicaSetReconcileState, VReplicaSetView>(controller_id))))
    .and(always(tla_forall(|vrs: VReplicaSetView| lift_state(Cluster::no_pending_req_msg_at_reconcile_state(controller_id, vrs.object_ref(), at_step_closure(VReplicaSetRecStepView::Init))))))
    .and(always(tla_forall(|vrs: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, vrs.object_ref(), at_step_closure(VReplicaSetRecStepView::AfterListPods))))))
    .and(always(tla_forall(|vrs: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, vrs.object_ref(), unwrap_local_state_closure(
        |s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod
    ))))))
    .and(always(tla_forall(|vrs: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, vrs.object_ref(), unwrap_local_state_closure(
        |s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod
    ))))))
    .and(always(tla_forall(|vrs: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, vrs.object_ref(), at_step_closure(VReplicaSetRecStepView::AfterUpdateVRSStatus))))))
    .and(always(lift_state(Cluster::no_pending_req_msg_at_reconcile_state(
        controller_id,
        vrs.object_ref(),
        cluster.reconcile_model(controller_id).done
    ))))
    .and(always(lift_state(Cluster::no_pending_req_msg_at_reconcile_state(
        controller_id,
        vrs.object_ref(),
        cluster.reconcile_model(controller_id).error
    ))))
    .and(always(tla_forall(|vrs: VReplicaSetView| lift_state(vrs_reconcile_request_only_interferes_with_itself(controller_id, vrs)))))
    .and(always(lift_state(every_msg_from_vrs_controller_carries_vrs_key(controller_id))))
}

pub proof fn derived_invariants_since_beginning_is_stable(vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    ensures valid(stable(derived_invariants_since_beginning(vrs, cluster, controller_id))),
{
    let a_to_p_1 = |v: VReplicaSetView| lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, v.object_ref()));
    let a_to_p_2 = |v: VReplicaSetView| lift_state(Cluster::no_pending_req_msg_at_reconcile_state(controller_id, v.object_ref(), at_step_closure(VReplicaSetRecStepView::Init)));
    let a_to_p_3 = |v: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, v.object_ref(), at_step_closure(VReplicaSetRecStepView::AfterListPods)));
    let a_to_p_4 = |v: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, v.object_ref(), unwrap_local_state_closure(|s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod)));
    let a_to_p_5 = |v: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, v.object_ref(), unwrap_local_state_closure(|s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod)));
    let a_to_p_6 = |v: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, v.object_ref(), at_step_closure(VReplicaSetRecStepView::AfterUpdateVRSStatus)));
    let a_to_p_7 = |v: VReplicaSetView| lift_state(vrs_reconcile_request_only_interferes_with_itself(controller_id, v));
    stable_and_always_n!(
        lift_state(Cluster::every_in_flight_msg_has_unique_id()),
        lift_state(Cluster::every_in_flight_msg_has_lower_id_than_allocator()),
        lift_state(Cluster::every_in_flight_req_msg_has_different_id_from_pending_req_msg_of_every_ongoing_reconcile(controller_id)),
        lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()),
        lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()),
        lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()),
        lift_state(Cluster::cr_objects_in_reconcile_satisfy_state_validation::<VReplicaSetView>(controller_id)),
        lift_state(cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id()),
        lift_state(Cluster::every_in_flight_msg_has_no_replicas_and_has_unique_id()),
        lift_state(Cluster::each_object_in_etcd_has_at_most_one_controller_owner()),
        lift_state(Cluster::cr_objects_in_schedule_satisfy_state_validation::<VReplicaSetView>(controller_id)),
        lift_state(Cluster::each_scheduled_object_has_consistent_key_and_valid_metadata(controller_id)),
        lift_state(Cluster::each_object_in_reconcile_has_consistent_key_and_valid_metadata(controller_id)),
        lift_state(Cluster::every_ongoing_reconcile_has_lower_id_than_allocator(controller_id)),
        lift_state(Cluster::ongoing_reconciles_is_finite(controller_id)),
        lift_state(Cluster::cr_objects_in_reconcile_have_correct_kind::<VReplicaSetView>(controller_id)),
        lift_state(Cluster::etcd_is_finite()),
        tla_forall(a_to_p_1),
        lift_state(Cluster::there_is_the_controller_state(controller_id)),
        lift_state(Cluster::there_is_no_request_msg_to_external_from_controller(controller_id)),
        lift_state(Cluster::cr_states_are_unmarshallable::<VReplicaSetReconcileState, VReplicaSetView>(controller_id)),
        tla_forall(a_to_p_2),
        tla_forall(a_to_p_3),
        tla_forall(a_to_p_4),
        tla_forall(a_to_p_5),
        tla_forall(a_to_p_6),
        lift_state(Cluster::no_pending_req_msg_at_reconcile_state(
            controller_id,
            vrs.object_ref(),
            cluster.reconcile_model(controller_id).done
        )),
        lift_state(Cluster::no_pending_req_msg_at_reconcile_state(
            controller_id,
            vrs.object_ref(),
            cluster.reconcile_model(controller_id).error
        )),
        tla_forall(a_to_p_7),
        lift_state(every_msg_from_vrs_controller_carries_vrs_key(controller_id))
    );
}

pub proof fn spec_entails_all_invariants(spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    requires
        spec.entails(lift_state(cluster.init())),
        spec.entails(always(lift_action(cluster.next()))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
    ensures spec.entails(derived_invariants_since_beginning(vrs, cluster, controller_id)),
{
    cluster.lemma_always_every_in_flight_msg_has_unique_id(spec);
    cluster.lemma_always_every_in_flight_msg_has_lower_id_than_allocator(spec);
    cluster.lemma_always_every_in_flight_req_msg_has_different_id_from_pending_req_msg_of_every_ongoing_reconcile(spec, controller_id);
    cluster.lemma_always_each_object_in_etcd_is_weakly_well_formed(spec);
    cluster.lemma_always_each_builtin_object_in_etcd_is_well_formed(spec);
    cluster.lemma_always_each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>(spec);
    cluster.lemma_always_cr_objects_in_reconcile_satisfy_state_validation::<VReplicaSetView>(spec, controller_id);
    cluster.lemma_always_every_in_flight_req_msg_from_controller_has_valid_controller_id(spec);
    cluster.lemma_always_every_in_flight_msg_has_no_replicas_and_has_unique_id(spec);
    cluster.lemma_always_each_object_in_etcd_has_at_most_one_controller_owner(spec);
    cluster.lemma_always_cr_objects_in_schedule_satisfy_state_validation::<VReplicaSetView>(spec, controller_id);
    cluster.lemma_always_each_scheduled_object_has_consistent_key_and_valid_metadata(spec, controller_id);
    cluster.lemma_always_each_object_in_reconcile_has_consistent_key_and_valid_metadata(spec, controller_id);
    cluster.lemma_always_every_ongoing_reconcile_has_lower_id_than_allocator(spec, controller_id);
    cluster.lemma_always_ongoing_reconciles_is_finite(spec, controller_id);
    cluster.lemma_always_cr_objects_in_reconcile_have_correct_kind::<VReplicaSetView>(spec, controller_id);
    cluster.lemma_always_etcd_is_finite(spec);
    let a_to_p_1 = |v: VReplicaSetView| lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, v.object_ref()));
    assert_by(spec.entails(always(tla_forall(a_to_p_1))), {
        assert forall |v: VReplicaSetView| spec.entails(always(#[trigger] a_to_p_1(v))) by {
            cluster.lemma_always_pending_req_of_key_is_unique_with_unique_id(spec, controller_id, v.object_ref());
        }
        spec_entails_always_tla_forall_equality(spec, a_to_p_1);
    });
    cluster.lemma_always_there_is_the_controller_state(spec, controller_id);
    lemma_always_there_is_no_request_msg_to_external_from_controller(spec, cluster, controller_id);
    cluster.lemma_always_cr_states_are_unmarshallable::<VReplicaSetReconciler, VReplicaSetReconcileState, VReplicaSetView, VoidEReqView, VoidERespView>(spec, controller_id);

    let a_to_p_2 = |v: VReplicaSetView| lift_state(Cluster::no_pending_req_msg_at_reconcile_state(controller_id, v.object_ref(), at_step_closure(VReplicaSetRecStepView::Init)));
    assert_by(spec.entails(always(tla_forall(a_to_p_2))), {
        assert forall |v: VReplicaSetView| spec.entails(always(#[trigger] a_to_p_2(v))) by {
            VReplicaSetReconcileState::marshal_preserves_integrity();
            VReplicaSetView::marshal_preserves_integrity();
            assert forall |cr, resp_o, pre_state: ReconcileLocalState|
                at_step_closure(VReplicaSetRecStepView::Init)((vrs_controller_model().reconcile_model.transition)(cr, resp_o, pre_state).0)
                implies (vrs_controller_model().reconcile_model.transition)(cr, resp_o, pre_state).1 is None by {
                let s_um = VReplicaSetReconcileState::unmarshal(pre_state)->Ok_0;
                let vrs_obj = VReplicaSetView::unmarshal(cr)->Ok_0;
                let resp_o_um: Option<ResponseView<VoidERespView>> = None;
                let (s_prime_um, _) = reconcile_core(vrs_obj, resp_o_um, s_um);
                assert(s_prime_um.reconcile_step != VReplicaSetRecStepView::Init);
            }
            assert forall |cr, resp_o, pre_state: ReconcileLocalState|
                at_step_closure(VReplicaSetRecStepView::Init)((cluster.reconcile_model(controller_id).transition)(cr, resp_o, pre_state).0)
                implies (cluster.reconcile_model(controller_id).transition)(cr, resp_o, pre_state).1 is None by {
                assert(cluster.controller_models[controller_id] == vrs_controller_model());
                assert((cluster.reconcile_model(controller_id).transition)(cr, resp_o, pre_state).0 ==
                       (vrs_controller_model().reconcile_model.transition)(cr, resp_o, pre_state).0);
            }
            cluster.lemma_always_no_pending_req_msg_at_reconcile_state(spec, controller_id, v.object_ref(), at_step_closure(VReplicaSetRecStepView::Init));
        }
        spec_entails_always_tla_forall_equality(spec, a_to_p_2);
    });
    let a_to_p_3 = |v: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, v.object_ref(), at_step_closure(VReplicaSetRecStepView::AfterListPods)));
    assert_by(spec.entails(always(tla_forall(a_to_p_3))), {
        assert forall |v: VReplicaSetView| spec.entails(always(#[trigger] a_to_p_3(v))) by {
            VReplicaSetReconcileState::marshal_preserves_integrity();
            VReplicaSetView::marshal_preserves_integrity();
            assert(cluster.controller_models[controller_id] == vrs_controller_model());
            cluster.lemma_always_pending_req_in_flight_or_resp_in_flight_at_reconcile_state(spec, controller_id, v.object_ref(), at_step_closure(VReplicaSetRecStepView::AfterListPods));
        }
        spec_entails_always_tla_forall_equality(spec, a_to_p_3);
    });
    let a_to_p_4 = |v: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, v.object_ref(), unwrap_local_state_closure(|s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod)));
    assert_by(spec.entails(always(tla_forall(a_to_p_4))), {
        assert forall |v: VReplicaSetView| spec.entails(always(#[trigger] a_to_p_4(v))) by {
            cluster.lemma_always_pending_req_in_flight_or_resp_in_flight_at_reconcile_state(spec, controller_id, v.object_ref(), unwrap_local_state_closure(|s: VReplicaSetReconcileState| s.reconcile_step is AfterCreatePod));
        }
        spec_entails_always_tla_forall_equality(spec, a_to_p_4);
    });
    let a_to_p_5 = |v: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, v.object_ref(), unwrap_local_state_closure(|s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod)));
    assert_by(spec.entails(always(tla_forall(a_to_p_5))), {
        assert forall |v: VReplicaSetView| spec.entails(always(#[trigger] a_to_p_5(v))) by {
            cluster.lemma_always_pending_req_in_flight_or_resp_in_flight_at_reconcile_state(spec, controller_id, v.object_ref(), unwrap_local_state_closure(|s: VReplicaSetReconcileState| s.reconcile_step is AfterDeletePod));
        }
        spec_entails_always_tla_forall_equality(spec, a_to_p_5);
    });
    let a_to_p_6 = |v: VReplicaSetView| lift_state(Cluster::pending_req_in_flight_or_resp_in_flight_at_reconcile_state(controller_id, v.object_ref(), at_step_closure(VReplicaSetRecStepView::AfterUpdateVRSStatus)));
    assert_by(spec.entails(always(tla_forall(a_to_p_6))), {
        assert forall |v: VReplicaSetView| spec.entails(always(#[trigger] a_to_p_6(v))) by {
            cluster.lemma_always_pending_req_in_flight_or_resp_in_flight_at_reconcile_state(spec, controller_id, v.object_ref(), at_step_closure(VReplicaSetRecStepView::AfterUpdateVRSStatus));
        }
        spec_entails_always_tla_forall_equality(spec, a_to_p_6);
    });
    cluster.lemma_always_no_pending_req_msg_at_reconcile_state(spec, controller_id, vrs.object_ref(), cluster.reconcile_model(controller_id).done);
    cluster.lemma_always_no_pending_req_msg_at_reconcile_state(spec, controller_id, vrs.object_ref(), cluster.reconcile_model(controller_id).error);
    let a_to_p_7 = |v: VReplicaSetView| lift_state(vrs_reconcile_request_only_interferes_with_itself(controller_id, v));
    assert_by(spec.entails(always(tla_forall(a_to_p_7))), {
        assert forall |v: VReplicaSetView| spec.entails(always(#[trigger] a_to_p_7(v))) by {
            lemma_always_vrs_reconcile_request_only_interferes_with_itself(spec, cluster, controller_id, v);
        }
        spec_entails_always_tla_forall_equality(spec, a_to_p_7);
    });
    lemma_always_every_msg_from_vrs_controller_carries_vrs_key(spec, cluster, controller_id);
    entails_always_and_n!(
        spec,
        lift_state(Cluster::every_in_flight_msg_has_unique_id()),
        lift_state(Cluster::every_in_flight_msg_has_lower_id_than_allocator()),
        lift_state(Cluster::every_in_flight_req_msg_has_different_id_from_pending_req_msg_of_every_ongoing_reconcile(controller_id)),
        lift_state(Cluster::each_object_in_etcd_is_weakly_well_formed()),
        lift_state(cluster.each_builtin_object_in_etcd_is_well_formed()),
        lift_state(cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()),
        lift_state(Cluster::cr_objects_in_reconcile_satisfy_state_validation::<VReplicaSetView>(controller_id)),
        lift_state(cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id()),
        lift_state(Cluster::every_in_flight_msg_has_no_replicas_and_has_unique_id()),
        lift_state(Cluster::each_object_in_etcd_has_at_most_one_controller_owner()),
        lift_state(Cluster::cr_objects_in_schedule_satisfy_state_validation::<VReplicaSetView>(controller_id)),
        lift_state(Cluster::each_scheduled_object_has_consistent_key_and_valid_metadata(controller_id)),
        lift_state(Cluster::each_object_in_reconcile_has_consistent_key_and_valid_metadata(controller_id)),
        lift_state(Cluster::every_ongoing_reconcile_has_lower_id_than_allocator(controller_id)),
        lift_state(Cluster::ongoing_reconciles_is_finite(controller_id)),
        lift_state(Cluster::cr_objects_in_reconcile_have_correct_kind::<VReplicaSetView>(controller_id)),
        lift_state(Cluster::etcd_is_finite()),
        tla_forall(a_to_p_1),
        lift_state(Cluster::there_is_the_controller_state(controller_id)),
        lift_state(Cluster::there_is_no_request_msg_to_external_from_controller(controller_id)),
        lift_state(Cluster::cr_states_are_unmarshallable::<VReplicaSetReconcileState, VReplicaSetView>(controller_id)),
        tla_forall(a_to_p_2),
        tla_forall(a_to_p_3),
        tla_forall(a_to_p_4),
        tla_forall(a_to_p_5),
        tla_forall(a_to_p_6),
        lift_state(Cluster::no_pending_req_msg_at_reconcile_state(
            controller_id,
            vrs.object_ref(),
            cluster.reconcile_model(controller_id).done
        )),
        lift_state(Cluster::no_pending_req_msg_at_reconcile_state(
            controller_id,
            vrs.object_ref(),
            cluster.reconcile_model(controller_id).error
        )),
        tla_forall(a_to_p_7),
        lift_state(every_msg_from_vrs_controller_carries_vrs_key(controller_id))
    );
}
}