import Proofs.KzgTrustedSetupOfBytes.Parser

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Cryptography.Bls (G1 G2)

variable {v : Input} {p : Points}

theorem success_decoded {st : TrustedSetup} (ok : reference v = .ok st) :
    ∃ p, Decoded v p ∧ st = p.setup := by
  have sized : Sized v := by
    by_contra bad
    rw [reference,if_neg bad] at ok
    contradiction
  have z := ok
  rw [split_decode sized] at z
  obtain ⟨xs,ys,zs,a,b,c⟩ := assemble_ok z
  obtain ⟨nx,hx⟩ := array_success _ _ _ a
  obtain ⟨ny,hy⟩ := array_success _ _ _ b
  obtain ⟨nz,hz⟩ := array_success _ _ _ c
  simp only [blocks,Array.size_ofFn,Array.getElem_ofFn] at nx ny nz hx hy hz
  let p : Points := ⟨fun i => xs[i.val]'(nx.symm ▸ i.isLt),
    fun i => ys[i.val]'(ny.symm ▸ i.isLt),fun i => zs[i.val]'(nz.symm ▸ i.isLt)⟩
  have h : Decoded v p := by
    refine ⟨sized,?_,?_,?_⟩
    · intro i
      have k := hx i.val i.isLt (nx.symm ▸ i.isLt)
      rw [decode_g1] at k
      cases d : G1.uncompress (block 48 v.lagrange i.val) <;> rw [d] at k
      · cases k
      · exact congrArg Except.ok (Except.ok.inj k)
    · intro i
      have k := hy i.val i.isLt (ny.symm ▸ i.isLt)
      rw [decode_g1] at k
      cases d : G1.uncompress (block 48 v.monomial i.val) <;> rw [d] at k
      · cases k
      · exact congrArg Except.ok (Except.ok.inj k)
    · intro i
      have k := hz i.val i.isLt (nz.symm ▸ i.isLt)
      rw [decode_g2] at k
      cases d : G2.uncompress (block 96 v.second i.val) <;> rw [d] at k
      · cases k
      · exact congrArg Except.ok (Except.ok.inj k)
  exact ⟨p,h,Except.ok.inj (ok.symm.trans h.success)⟩

theorem status_invalid (bad : ∀ p, ¬Decoded v p) : status v = 21 := by
  unfold status
  cases h : reference v with
  | error _ => rfl
  | ok _ =>
    obtain ⟨p,r,_⟩ := success_decoded h
    exact (bad p r).elim

theorem Decoded.status_ok (h : Decoded v p) : status v = 0 := by rw [status,h.success]

#print axioms success_decoded
#print axioms status_invalid
#print axioms Decoded.status_ok

end Crypto.Kzg.TrustedSetupOfBytes
