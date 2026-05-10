use crate::kubernetes_api_objects::spec::prelude::*;
use crate::kubernetes_cluster::spec::{cluster::*, controller::types::*, message::*};
use crate::reconciler::spec::io::*;
use crate::temporal_logic::{defs::*, rules::*};
use crate::vreplicaset_controller::{
    model::{install::*, reconciler::*},
    proof::{helper_lemmas::*, liveness::{resource_match::*, spec::*, terminate}, predicate::*, helper_invariants},
    trusted::{
        liveness_theorem::*, 
        rely_guarantee::*,
        spec_types::*, 
        step::*
    },
};
use vstd::prelude::*;

verus! {

pub proof fn eventually_stable_reconciliation_holds(spec: TempPred<ClusterState>, cluster: Cluster, controller_id: int)
    requires
        spec.entails(lift_state(cluster.init())),
        // The cluster always takes an action, and the relevant actions satisfy weak fairness.
        spec.entails(next_with_wf(cluster, controller_id)),
        // The vrs type is installed in the cluster.
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        // The vrs controller runs in the cluster.
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        // No other controllers interfere with the vrs controller.
        forall |other_id| cluster.controller_models.remove(controller_id).contains_key(other_id)
            ==> spec.entails(always(lift_state(#[trigger] vrs_rely(other_id)))),
    ensures
        spec.entails(vrs_eventually_stable_reconciliation()),
{
    assert forall |vrs: VReplicaSetView| #[trigger] spec.entails(vrs_eventually_stable_reconciliation_per_cr(vrs)) by {
        eventually_stable_reconciliation_holds_per_cr(spec, vrs, cluster, controller_id);
    }
    spec_entails_tla_forall(spec, |vrs: VReplicaSetView| vrs_eventually_stable_reconciliation_per_cr(vrs));
}

pub proof fn eventually_stable_reconciliation_holds_per_cr(spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    requires
        spec.entails(lift_state(cluster.init())),
        // The cluster always takes an action, and the relevant actions satisfy weak fairness.
        spec.entails(next_with_wf(cluster, controller_id)),
        // The vrs type is installed in the cluster.
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        // The vrs controller runs in the cluster.
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        // No other controllers interfere with the vrs controller.
        forall |other_id| cluster.controller_models.remove(controller_id).contains_key(other_id)
            ==> spec.entails(always(lift_state(#[trigger] vrs_rely(other_id)))),
    ensures
        spec.entails(vrs_eventually_stable_reconciliation_per_cr(vrs)),
{
}

proof fn spec_before_phase_n_entails_true_leads_to_current_state_matches(i: nat, spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    requires
        1 <= i <= 6,
        valid(stable(spec.and(spec_before_phase_n(i, vrs, cluster, controller_id)))),
        spec.and(spec_before_phase_n(i + 1, vrs, cluster, controller_id)).entails(true_pred().leads_to(always(lift_state(current_state_matches(vrs))))),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        forall |other_id| cluster.controller_models.remove(controller_id).contains_key(other_id)
            ==> spec.entails(always(lift_state(#[trigger] vrs_rely(other_id)))),
    ensures spec.and(spec_before_phase_n(i, vrs, cluster, controller_id)).entails(true_pred().leads_to(always(lift_state(current_state_matches(vrs))))),
{
}

proof fn lemma_true_leads_to_always_current_state_matches(provided_spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int) 
    requires
        // The cluster always takes an action, and the relevant actions satisfy weak fairness.
        provided_spec.entails(next_with_wf(cluster, controller_id)),
        // The vrs type is installed in the cluster.
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        // The vrs controller runs in the cluster.
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        // No other controllers interfere with the vrs controller.
        forall |other_id| cluster.controller_models.remove(controller_id).contains_key(other_id)
            ==> provided_spec.entails(always(lift_state(#[trigger] vrs_rely(other_id)))),
    ensures
        provided_spec.and(assumption_and_invariants_of_all_phases(vrs, cluster, controller_id)).entails(true_pred().leads_to(always(lift_state(current_state_matches(vrs))))),
{
    let spec = provided_spec.and(assumption_and_invariants_of_all_phases(vrs, cluster, controller_id));
    // assert non-interference property on combined spec.
    assert forall |other_id| cluster.controller_models.remove(controller_id).contains_key(other_id) 
        implies spec.entails(always(lift_state(#[trigger] vrs_rely(other_id)))) by {
        if cluster.controller_models.remove(controller_id).contains_key(other_id) {
            assert(provided_spec.entails(always(lift_state(vrs_rely(other_id)))));
            entails_and_different_temp(
                provided_spec,
                assumption_and_invariants_of_all_phases(vrs, cluster, controller_id),
                always(lift_state(vrs_rely(other_id))),
                true_pred()
            );
            assert(spec.entails(always(lift_state(vrs_rely(other_id))).and(true_pred())));
            temp_pred_equality(
                always(lift_state(vrs_rely(other_id))).and(true_pred()),
                always(lift_state(vrs_rely(other_id)))
            );
        }
    }

    let reconcile_idle = lift_state(|s: ClusterState| { !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref()) });
    let reconcile_scheduled = lift_state(|s: ClusterState| {
        &&& !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())
        &&& s.scheduled_reconciles(controller_id).contains_key(vrs.object_ref())
    });
    let at_init = lift_state(no_pending_req_at_vrs_step_with_vrs(vrs, controller_id, VReplicaSetRecStepView::Init));
    let diff_at_init = |diff| lift_state(
        |s: ClusterState| {
            &&& no_pending_req_at_vrs_step_with_vrs(vrs, controller_id, VReplicaSetRecStepView::Init)(s)
            &&& num_diff_pods_is(vrs, diff)(s)
        }
    );
    let stronger_post = |s: ClusterState| {
        &&& current_state_matches(vrs)(s)
        &&& no_pending_req_at_vrs_step_with_vrs(vrs, controller_id, VReplicaSetRecStepView::Done)(s)
    };

    // The use of termination property ensures spec |= true ~> reconcile_idle.
    terminate::reconcile_eventually_terminates(spec, cluster, controller_id);
    use_tla_forall(
        spec,
        |key: ObjectRef| 
            true_pred().leads_to(lift_state(|s: ClusterState| !s.ongoing_reconciles(controller_id).contains_key(key))),
        vrs.object_ref()
    );
    always_tla_forall_apply(
        spec,
        |vrs: VReplicaSetView| lift_state(Cluster::pending_req_of_key_is_unique_with_unique_id(controller_id, vrs.object_ref())),
        vrs
    );

    // Then we can continue to show that spec |= reconcile_idle ~> []current_state_matches(vrs).

    // The following two lemmas show that spec |= reconcile_idle ~> init /\ no_pending_req.
    lemma_from_reconcile_idle_to_scheduled(spec, vrs, cluster, controller_id);
    lemma_from_scheduled_to_init_step(spec, vrs, cluster, controller_id);

    // Show that true == exists |diff| num_diff_pods_is(diff).
    assert_by(true_pred::<ClusterState>() == tla_exists(|diff| lift_state(num_diff_pods_is(vrs, diff))), {
        let exists_num_diff_pods_is = tla_exists(|diff| lift_state(num_diff_pods_is(vrs, diff)));
        assert forall |ex: Execution<ClusterState>|
        true_pred::<ClusterState>().satisfied_by(ex) implies #[trigger] exists_num_diff_pods_is.satisfied_by(ex) by {
            let s = ex.head();
            let pods = matching_pods(vrs, s.resources());
            let diff = pods.len() - vrs.spec.replicas.unwrap_or(1);

            // Instantiate exists statement.
            assert((|diff| lift_state(num_diff_pods_is(vrs, diff)))(diff).satisfied_by(ex));
        }
        assert(valid(true_pred::<ClusterState>().implies(exists_num_diff_pods_is)));
        temp_pred_equality(true_pred::<ClusterState>(), tla_exists(|diff| lift_state(num_diff_pods_is(vrs, diff))));
    });

    // Show that init /\ no_pending_req ~> exists |diff| (num_diff_pods_is(diff) /\ init)
    assert_by(spec.entails(at_init.leads_to(tla_exists(diff_at_init))), {
        assert forall |ex: Execution<ClusterState>|
        at_init.satisfied_by(ex) implies #[trigger] tla_exists(diff_at_init).satisfied_by(ex) by {
            assert(tla_exists(|diff| lift_state(num_diff_pods_is(vrs, diff))).satisfied_by(ex));
            let diff = choose |diff| lift_state(#[trigger] num_diff_pods_is(vrs, diff)).satisfied_by(ex);
            assert(diff_at_init(diff).satisfied_by(ex));
        }
        always_implies_to_leads_to(spec, at_init, tla_exists(diff_at_init));
    });

    // The following shows exists |diff| (num_diff_pods_is(diff) /\ init) ~> current_state_matches(vrs)
    assert forall |diff| #[trigger] spec.entails(diff_at_init(diff).leads_to(lift_state(stronger_post))) by {
        lemma_from_diff_and_init_to_current_state_matches(vrs, spec, cluster, controller_id, diff);
    }
    leads_to_exists_intro(spec, diff_at_init, lift_state(stronger_post));

    // Chain everything together
    leads_to_trans_n!(
        spec,
        true_pred(),
        reconcile_idle,
        reconcile_scheduled,
        at_init,
        tla_exists(diff_at_init),
        lift_state(stronger_post)
    );

    // Further prove stability
    lemma_current_state_matches_is_stable(spec, vrs, true_pred(), cluster, controller_id);
}

proof fn lemma_from_reconcile_idle_to_scheduled(spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    requires
        spec.entails(always(lift_action(cluster.next()))),
        spec.entails(tla_forall(|i| cluster.schedule_controller_reconcile().weak_fairness((controller_id, i)))),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        spec.entails(always(lift_state(desired_state_is(vrs)))),
    ensures
        spec.entails(lift_state(|s: ClusterState| { !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref()) })
        .leads_to(lift_state(|s: ClusterState| {
            &&& !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())
            &&& s.scheduled_reconciles(controller_id).contains_key(vrs.object_ref())
        }))),
{
}

proof fn lemma_from_scheduled_to_init_step(spec: TempPred<ClusterState>, vrs: VReplicaSetView, cluster: Cluster, controller_id: int)
    requires
        spec.entails(always(lift_action(cluster.next()))),
        spec.entails(tla_forall(|i: (Option<Message>, Option<ObjectRef>)| cluster.controller_next().weak_fairness((controller_id, i.0, i.1)))),
        cluster.controller_models.contains_pair(controller_id, vrs_controller_model()),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        spec.entails(always(lift_state(Cluster::crash_disabled(controller_id)))),
        spec.entails(always(lift_state(Cluster::each_scheduled_object_has_consistent_key_and_valid_metadata(controller_id)))),
        spec.entails(always(lift_state(helper_invariants::vrs_in_schedule_has_spec_and_uid_as(controller_id, vrs)))),
        spec.entails(always(lift_state(Cluster::cr_states_are_unmarshallable::<VReplicaSetReconcileState, VReplicaSetView>(controller_id)))),
        spec.entails(always(lift_state(desired_state_is(vrs)))),
        spec.entails(always(lift_state(helper_invariants::vrs_in_ongoing_reconciles_has_only_one_owner_ref_and_no_deletion_timestamp(vrs, controller_id)))),
        cluster.controller_models[controller_id].reconcile_model 
            == Cluster::installed_reconcile_model::<VReplicaSetReconciler, VReplicaSetReconcileState, VReplicaSetView, VoidEReqView, VoidERespView>(),
    ensures
        spec.entails(lift_state(|s: ClusterState| {
            &&& !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())
            &&& s.scheduled_reconciles(controller_id).contains_key(vrs.object_ref())
        }).leads_to(lift_state(
            no_pending_req_at_vrs_step_with_vrs(vrs, controller_id, VReplicaSetRecStepView::Init)
        ))),
{
}

}
