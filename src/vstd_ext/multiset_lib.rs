// Copyright 2022 VMware, Inc.
// SPDX-License-Identifier: MIT
#![allow(unused_imports)]
use vstd::{multiset::*, prelude::*};

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    vstd::multiset::lemma_multiset_empty_len::<V>(m);
    if forall |v| m.count(v) == 0 {
        assert(m =~= Multiset::<V>::empty());
    }
    if m.len() == 0 {
        assert(m =~= Multiset::<V>::empty());
        assert forall |v| m.count(v) == 0 by {
            assert(Multiset::<V>::empty().count(v) == 0);
        };
    }
}

pub proof fn filtered_size_is_zero_means_no_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures (m.filter(f).len() == 0) == (forall |v: V| !(#[trigger] m.contains(v) && f(v)))
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if m.filter(f).len() == 0 {
        vstd::multiset::lemma_multiset_empty_len::<V>(m.filter(f));
        assert(m.filter(f) =~= Multiset::<V>::empty());
        assert forall |v: V| !(#[trigger] m.contains(v) && f(v)) by {
            if m.contains(v) && f(v) {
                assert(m.filter(f).count(v) == m.count(v));
                assert(m.filter(f).count(v) > 0);
                assert(m.filter(f).len() > 0);
                assert(false);
            }
        };
    }
    if forall |v: V| !(#[trigger] m.contains(v) && f(v)) {
        assert forall |v: V| m.filter(f).count(v) == 0 by {
            if f(v) {
                assert(!(m.contains(v) && f(v)));
                assert(!m.contains(v));
                assert(m.count(v) == 0);
                assert(m.filter(f).count(v) == m.count(v));
            } else {
                assert(m.filter(f).count(v) == 0);
            }
        };
        vstd::multiset::lemma_multiset_empty_len::<V>(m.filter(f));
        assert(m.filter(f) =~= Multiset::<V>::empty());
    }
}

pub proof fn filtered_size_is_one_means_only_one_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures
        (m.filter(f).len() == 1) == {
            &&& exists |v| #[trigger] m.contains(v) && f(v)
            &&& forall |v| #[trigger] m.contains(v) && f(v) ==> {
                &&& m.count(v) == 1
                &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
            }
        }
{
    broadcast use vstd::multiset::group_multiset_axioms;
    vstd::multiset::lemma_multiset_empty_len::<V>(m.filter(f));
    if m.filter(f).len() == 1 {
        // The filtered multiset is nonempty, so there exists some element
        assert(m.filter(f).len() > 0);
        let w = m.filter(f).choose();
        assert(m.filter(f).count(w) > 0);
        assert(f(w));
        assert(m.filter(f).count(w) == m.count(w));
        assert(m.contains(w) && f(w));
        // Show that m.count(w) == 1
        // m.filter(f).count(w) <= m.filter(f).len() == 1
        assert(m.filter(f).count(w) <= m.filter(f).len());
        assert(m.filter(f).count(w) == 1);
        assert(m.count(w) == 1);
        // Show uniqueness
        assert forall |v| #[trigger] m.contains(v) && f(v) implies {
            &&& m.count(v) == 1
            &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
        } by {
            assert(m.filter(f).count(v) == m.count(v));
            assert(m.filter(f).count(v) > 0);
            // If v != w, then m.filter(f).count(v) + m.filter(f).count(w) <= m.filter(f).len() == 1
            // But both are > 0, contradiction
            if v != w {
                // We need: m.filter(f) has count >= 1 for both v and w
                // Use the singleton: m.filter(f) >= singleton(v) + singleton(w)
                // so m.filter(f).len() >= 2
                let mf = m.filter(f);
                assert(mf.count(v) >= 1);
                assert(mf.count(w) >= 1);
                // Use axiom_len_add: mf.len() >= mf.count(v) + mf.count(w) >= 2?
                // mf.count(v) + mf.count(w) <= mf.len() when v != w? Not directly.
                // Use: mf.sub(Multiset::singleton(v)).len() == mf.len() - 1 == 0
                // mf.sub(singleton(v)) has count(w) = mf.count(w) >= 1 > 0
                // But mf.sub(singleton(v)).len() == 0 means all counts are 0 - contradiction
                let mf_sub = mf.sub(Multiset::singleton(v));
                assert(mf_sub.count(w) == mf.count(w) - if mf.count(w) >= Multiset::singleton(v).count(w) { Multiset::singleton(v).count(w) } else { mf.count(w) });
                assert(Multiset::singleton(v).count(w) == 0);
                assert(mf_sub.count(w) == mf.count(w));
                assert(mf_sub.count(w) >= 1);
                // mf_sub.len() == mf.len() - 1 == 0 since mf contains at least singleton(v)
                assert(Multiset::singleton(v).subset_of(mf));
                assert(mf_sub.len() == mf.len() - Multiset::singleton(v).len());
                assert(mf_sub.len() == 0);
                lemma_multiset_empty_len::<V>(mf_sub);
                assert(mf_sub.count(w) == 0);
                assert(false);
            }
            assert(m.count(v) == 1);
            assert forall |u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
                assert(m.filter(f).count(u) == m.count(u));
                assert(m.filter(f).count(u) > 0);
                if u != v {
                    let mf = m.filter(f);
                    let mf_sub = mf.sub(Multiset::singleton(v));
                    assert(Multiset::singleton(v).count(u) == 0);
                    assert(mf_sub.count(u) == mf.count(u));
                    assert(mf_sub.count(u) >= 1);
                    assert(Multiset::singleton(v).subset_of(mf));
                    assert(mf_sub.len() == mf.len() - Multiset::singleton(v).len());
                    assert(mf_sub.len() == 0);
                    lemma_multiset_empty_len::<V>(mf_sub);
                    assert(mf_sub.count(u) == 0);
                    assert(false);
                }
            };
        };
    }
    if {
        &&& exists |v| #[trigger] m.contains(v) && f(v)
        &&& forall |v| #[trigger] m.contains(v) && f(v) ==> {
            &&& m.count(v) == 1
            &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
        }
    } {
        let v0 = choose |v| m.contains(v) && f(v);
        assert(m.contains(v0) && f(v0));
        assert(m.count(v0) == 1);
        // m.filter(f).count(v0) == m.count(v0) == 1
        assert(m.filter(f).count(v0) == m.count(v0));
        assert(m.filter(f).count(v0) == 1);
        // All other elements have filter-count 0
        assert forall |u: V| u != v0 implies m.filter(f).count(u) == 0 by {
            if f(u) {
                assert(m.filter(f).count(u) == m.count(u));
                if m.contains(u) {
                    // m.contains(u) && f(u), so u == v0 by uniqueness
                    assert(u == v0);
                    assert(false);
                } else {
                    assert(m.count(u) == 0);
                }
            } else {
                assert(m.filter(f).count(u) == 0);
            }
        };
        // m.filter(f) == Multiset::singleton(v0)
        assert(m.filter(f) =~= Multiset::singleton(v0)) by {
            assert forall |u: V| m.filter(f).count(u) == Multiset::singleton(v0).count(u) by {
                if u == v0 {
                    assert(Multiset::singleton(v0).count(v0) == 1);
                } else {
                    assert(Multiset::singleton(v0).count(u) == 0);
                }
            };
        };
        assert(m.filter(f).len() == Multiset::singleton(v0).len());
    }
}

}
