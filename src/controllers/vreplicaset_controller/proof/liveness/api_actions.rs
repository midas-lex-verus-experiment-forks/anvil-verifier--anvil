// Copyright 2022 VMware, Inc.
// SPDX-License-Identifier: MIT
#![allow(unused_imports)]
use crate::kubernetes_api_objects::spec::prelude::*;
use crate::kubernetes_cluster::spec::{
    api_server::{state_machine::*, types::*},
    cluster::*,
    message::*,
};
use crate::kubernetes_cluster::proof::api_server::generated_name_reflects_prefix;
use crate::temporal_logic::{defs::*, rules::*};
use crate::vreplicaset_controller::{
    model::{install::*, reconciler::*},
    proof::{helper_invariants, helper_lemmas, predicate::*},
    trusted::{liveness_theorem::*, rely_guarantee::*, spec_types::*, step::*},
};
use crate::vstd_ext::{map_lib::*, seq_lib::*, set_lib::*};
use vstd::{map::*, map_lib::*, prelude::*};

verus! {

pub proof fn lemma_api_request_other_than_pending_req_msg_maintains_matching_pods(
    s: ClusterState, s_prime: ClusterState, vrs: VReplicaSetView, cluster: Cluster, controller_id: int, 
    msg: Message,
)
    requires
        cluster.next_step(s, s_prime, Step::APIServerStep(Some(msg))),
        Cluster::each_object_in_etcd_is_weakly_well_formed()(s),
        cluster.each_builtin_object_in_etcd_is_well_formed()(s),
        cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()(s),
        cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id()(s),
        Cluster::every_msg_from_key_is_pending_req_msg_of(controller_id, vrs.object_ref())(s),
        Cluster::each_object_in_etcd_has_at_most_one_controller_owner()(s),
        helper_invariants::no_other_pending_request_interferes_with_vrs_reconcile(vrs, controller_id)(s),
        (!Cluster::pending_req_msg_is(controller_id, s, vrs.object_ref(), msg)
            || !s.ongoing_reconciles(controller_id).contains_key(vrs.object_ref())),
    ensures
        matching_pods(vrs, s.resources()) == matching_pods(vrs, s_prime.resources()),
{
}

pub proof fn lemma_api_request_other_than_pending_req_msg_maintains_etcd_vrs_status(
    s: ClusterState, s_prime: ClusterState, vrs: VReplicaSetView, cluster: Cluster, controller_id: int, 
    msg: Message,
)
    requires
        cluster.next_step(s, s_prime, Step::APIServerStep(Some(msg))),
        Cluster::each_object_in_etcd_is_weakly_well_formed()(s),
        cluster.each_builtin_object_in_etcd_is_well_formed()(s),
        cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()(s),
        cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id()(s),
        Cluster::each_object_in_etcd_has_at_most_one_controller_owner()(s),
        helper_invariants::no_other_pending_request_interferes_with_vrs_reconcile(vrs, controller_id)(s),
        msg.src != HostId::Controller(controller_id, vrs.object_ref()),
        desired_state_is(vrs)(s),
        desired_state_is(vrs)(s_prime),
        VReplicaSetView::unmarshal(s.resources()[vrs.object_ref()])->Ok_0.status is Some,
        VReplicaSetView::unmarshal(s.resources()[vrs.object_ref()])->Ok_0.status->0.replicas == vrs.spec.replicas.unwrap_or(1),
    ensures
        VReplicaSetView::unmarshal(s_prime.resources()[vrs.object_ref()])->Ok_0.status is Some,
        VReplicaSetView::unmarshal(s_prime.resources()[vrs.object_ref()])->Ok_0.status->0.replicas == vrs.spec.replicas.unwrap_or(1),
{
    VReplicaSetView::marshal_preserves_integrity();
    if resource_get_then_update_status_request_msg(vrs.object_ref())(msg) {
        let req = msg.content.get_get_then_update_status_request();
        assert(helper_invariants::no_other_pending_get_then_update_status_request_interferes_with_vrs_reconcile(req, vrs)(s));
        assert(req.key() == vrs.object_ref());
        assert(false);
    }
    if resource_update_status_request_msg(vrs.object_ref())(msg) {
        let req = msg.content.get_update_status_request();
        assert(helper_invariants::no_other_pending_update_status_request_interferes_with_vrs_reconcile(req, vrs)(s));
        assert(req.key() == vrs.object_ref());
        assert(false);
    }
}

pub proof fn lemma_list_pods_request_returns_ok_list_resp_containing_matching_pods(
    s: ClusterState, s_prime: ClusterState, vrs: VReplicaSetView, cluster: Cluster, controller_id: int, 
    msg: Message,
) -> (resp_msg: Message)
    requires
        cluster.next_step(s, s_prime, Step::APIServerStep(Some(msg))),
        req_msg_is_list_pods_req(vrs, msg),
        desired_state_is(vrs)(s),
        Cluster::each_object_in_etcd_is_weakly_well_formed()(s),
        cluster.each_builtin_object_in_etcd_is_well_formed()(s),
        cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()(s),
        cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id()(s),
        Cluster::etcd_is_finite()(s),
    ensures
        resp_msg == handle_list_request_msg(msg, s.api_server).1,
        resp_msg_is_ok_list_resp_containing_matching_pods(s_prime, vrs, resp_msg),
{
    let r = arbitrary(); // TODO -- repalce with the right return value and finish the proof
    r
}

pub proof fn lemma_create_matching_pod_request_adds_matching_pod_and_returns_ok(
    s: ClusterState, s_prime: ClusterState, vrs: VReplicaSetView, cluster: Cluster, controller_id: int, 
    msg: Message,
) -> (resp_msg: Message)
    requires
        cluster.next_step(s, s_prime, Step::APIServerStep(Some(msg))),
        req_msg_is_create_matching_pod_req(vrs, msg),
        desired_state_is(vrs)(s),
        Cluster::each_object_in_etcd_is_weakly_well_formed()(s),
        cluster.each_builtin_object_in_etcd_is_well_formed()(s),
        cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()(s),
        cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id()(s),
        Cluster::every_msg_from_key_is_pending_req_msg_of(controller_id, vrs.object_ref())(s),
        helper_invariants::no_other_pending_request_interferes_with_vrs_reconcile(vrs, controller_id)(s),
        Cluster::etcd_is_finite()(s),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
    ensures
        resp_msg == handle_create_request_msg(cluster.installed_types, msg, s.api_server).1,
        resp_msg.content.get_create_response().res is Ok,
        matching_pods(vrs, s.resources()).insert(
            new_obj_in_etcd(
                s, cluster, 
                CreateRequest {
                    namespace: vrs.metadata.namespace.unwrap(),
                    obj: make_pod(vrs).marshal(),
                }
            )
        ) == matching_pods(vrs, s_prime.resources()),
        matching_pods(vrs, s.resources()).len() + 1 == matching_pods(vrs, s_prime.resources()).len(),
{
    let r = arbitrary(); // TODO -- please replace this with the right return value/expression, and
                         // finish the proof
    r
}

pub proof fn lemma_get_then_delete_matching_pod_request_deletes_matching_pod_and_returns_ok(
    s: ClusterState, s_prime: ClusterState, vrs: VReplicaSetView, cluster: Cluster, controller_id: int, 
    msg: Message,
) -> (resp_msg: Message)
    requires
        cluster.next_step(s, s_prime, Step::APIServerStep(Some(msg))),
        req_msg_is_get_then_delete_matching_pod_req(vrs, controller_id, msg)(s),
        Cluster::each_object_in_etcd_is_weakly_well_formed()(s),
        cluster.each_builtin_object_in_etcd_is_well_formed()(s),
        cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()(s),
        cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id()(s),
        Cluster::every_msg_from_key_is_pending_req_msg_of(controller_id, vrs.object_ref())(s),
        helper_invariants::no_other_pending_request_interferes_with_vrs_reconcile(vrs, controller_id)(s),
        Cluster::etcd_is_finite()(s),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
    ensures
        resp_msg == handle_get_then_delete_request_msg(msg, s.api_server).1,
        resp_msg.content.get_get_then_delete_response().res is Ok,
        // identifies specific pod deleted.
        ({
            let state = VReplicaSetReconcileState::unmarshal(s.ongoing_reconciles(controller_id)[vrs.object_ref()].local_state).unwrap();
            let filtered_pods = state.filtered_pods.unwrap();
            let filtered_pod_keys = filtered_pods.map_values(|p: PodView| p.object_ref());
            let diff = state.reconcile_step->AfterDeletePod_0;
            matching_pods(vrs, s_prime.resources()) == matching_pods(vrs, s.resources()).remove(
                s.resources()[filtered_pod_keys[diff as int]]
            )
        }),
        // should be an obvious corollary of `generated_name_is_unique`.
        matching_pods(vrs, s.resources()).len() == matching_pods(vrs, s_prime.resources()).len() + 1,
{
    let r = arbitrary(); // TODO -- replace with the right return value/expression, and finish 
                         // the proof
    r
}

pub proof fn lemma_get_then_update_vrs_status_request_updates_vrs_status_and_returns_ok(
    s: ClusterState, s_prime: ClusterState, vrs: VReplicaSetView, cluster: Cluster, controller_id: int, 
    msg: Message,
) -> (resp_msg: Message)
    requires
        cluster.next_step(s, s_prime, Step::APIServerStep(Some(msg))),
        Cluster::each_object_in_etcd_is_weakly_well_formed()(s),
        cluster.each_builtin_object_in_etcd_is_well_formed()(s),
        cluster.each_custom_object_in_etcd_is_well_formed::<VReplicaSetView>()(s),
        cluster.every_in_flight_req_msg_from_controller_has_valid_controller_id()(s),
        Cluster::every_msg_from_key_is_pending_req_msg_of(controller_id, vrs.object_ref())(s),
        helper_invariants::no_other_pending_request_interferes_with_vrs_reconcile(vrs, controller_id)(s),
        Cluster::etcd_is_finite()(s),
        cluster.type_is_installed_in_cluster::<VReplicaSetView>(),
        desired_state_is(vrs)(s),
        desired_state_is(vrs)(s_prime),
        req_msg_is_the_in_flight_get_then_update_status_req_at_get_then_update_status_step(vrs, controller_id, msg)(s),
    ensures
        resp_msg == handle_get_then_update_status_request_msg(cluster.installed_types, msg, s.api_server).1,
        resp_msg.content.get_get_then_update_status_response().res is Ok,
        s_prime.resources().contains_key(vrs.object_ref()),
        ({
            let etcd_vrs = VReplicaSetView::unmarshal(s_prime.resources()[vrs.object_ref()]).unwrap();
            &&& etcd_vrs.status is Some
            &&& etcd_vrs.status->0.replicas == etcd_vrs.spec.replicas.unwrap_or(1)
        }),
        matching_pods(vrs, s.resources()).len() == matching_pods(vrs, s_prime.resources()).len(),

{
    let req = msg.content.get_get_then_update_status_request();
    let current_obj = s.resources()[req.key()];
    assert(current_obj.metadata.owner_references_contains(req.owner_ref)) by {
        assert(current_obj.metadata.owner_references->0.filter(controller_owner_filter())
            .contains(current_obj.metadata.owner_references->0.filter(controller_owner_filter())[0]));
        seq_filter_contains_implies_seq_contains(current_obj.metadata.owner_references->0, controller_owner_filter(), req.owner_ref);
    }
    assert(matching_pod_entries(vrs, s.resources()) == matching_pod_entries(vrs, s_prime.resources())) by {
        assert(req.obj.kind == VReplicaSetView::kind());
    }
    helper_lemmas::matching_pods_equal_to_matching_pod_entries_values(vrs, s.resources());
    helper_lemmas::matching_pods_equal_to_matching_pod_entries_values(vrs, s_prime.resources());
    return handle_get_then_update_status_request_msg(cluster.installed_types, msg, s.api_server).1;
}

}
