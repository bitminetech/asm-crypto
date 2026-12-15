import Proofs.KzgBatchInverse.RISCVDown

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


variable {c d : Context} {s t b v u w : CPU} {i : Nat} {pre x : Fr} {xs : List Fr}
  {es fs : List (List Access)}

structure Advanced (c : Context) (i : Nat) (pre x : Fr) (s t : CPU) : Prop where
  regs : Cursor c i 170 t
  effect : Advance c.req c.frame i pre x (view s) (view t)

theorem Forward.skip (h : Forward c i pre x s t) (zero : encodeValue x = 0) :
    Advanced c i pre x s t :=
  ⟨by simpa only [if_pos zero] using h.regs,
   Advance.zero h.regs.layout.toSpace h.args.bound h.store h.args.first zero⟩

theorem Forward.start (h : Forward c i pre x s t) (nz : encodeValue x ≠ 0) :
    Cursor c i 144 t := by simpa only [if_neg nz] using h.regs

theorem Forward.finish (h : Forward c i pre x s t) (nz : encodeValue x ≠ 0)
    (mul : Multiplied c i .forward pre x t u) (save : SavedBlock c i 154 .product u w es) :
    Advanced c i pre x s w :=
  ⟨save.cursor,Advance.nonzero h.regs.layout.toSpace h.args.bound h.store nz mul.effect save.store⟩

theorem advance_pair (same : Public c d) (h : Forward c i pre x s t) (g : Forward d i pre x b v)
    (nz : encodeValue x ≠ 0) :
    ∃ u w, ∃ es : List (List Access), c.Path t es u ∧ d.Path v es w ∧ es.length ≤ 12 + Multiply.cost ∧
      Advanced c i pre x s u ∧ Advanced d i pre x b w := by
  obtain ⟨u,w,es,p,q,len,l,r⟩ := product_pair (site := .forward) same
    (h.start nz) (g.start nz) h.ptr g.ptr h.args g.args
  have a : Cursor c i 154 u := l.regs
  have z : Cursor d i 154 w := r.regs
  have left := a.save (k := .product) h.args.bound (by intro e;cases e) (keepProduct_checked c.entry)
  have right := z.save (k := .product) g.args.bound (by intro e;cases e) (keepProduct_checked d.entry)
  obtain ⟨eq,n⟩ := a.save_public (k := .product) z same h.args.bound
    (by intro e;cases e) (by intro e;cases e)
  have path := right.path
  rw [← eq] at path
  refine ⟨_,_,_,p.append left.path,q.append path,?_,h.finish nz l left,g.finish nz r right⟩
  rw [List.length_append]
  omega

theorem Advanced.done (h : Advanced c i pre x s t) (p : Passed c (i+1) 74 t u es) :
    (engine c).Descended i pre x s u := by
  refine ⟨p.regs,?_⟩
  change Advance c.req c.frame i pre x (view s) (view u)
  rw [p.mem]
  exact h.effect

theorem increment_pair (same : Public c d) (h : Advanced c i pre x s t)
    (g : Advanced d i pre x b v) :
    ∃ u w, ∃ es : List (List Access), c.Path t es u ∧ d.Path v es w ∧ es.length ≤ 2 ∧
      (engine c).Descended i pre x s u ∧ (engine d).Descended i pre x b w := by
  obtain ⟨eq,n⟩ := h.regs.increment_public g.regs same
  have a := h.regs.increment
  have z := g.regs.increment
  have right := z.path
  rw [← eq] at right
  exact ⟨_,_,_,a.path,right,n,h.done a,g.done z⟩

def downBound := 38 + Multiply.cost

theorem descend (same : Public c d) (a : (engine c).Down i pre (x::xs) s)
    (z : (engine d).Down i pre (x::xs) b) :
    ∃ u w, ∃ es : List (List Access), c.Path s es u ∧ d.Path b es w ∧ es.length ≤ downBound ∧
      (engine c).Descended i pre x s u ∧ (engine d).Descended i pre x b w := by
  obtain ⟨t,v,es,p,q,bound,h,g⟩ := forward_pair same a z
  by_cases zero : encodeValue x = 0
  · obtain ⟨u,w,fs,l,r,n,left,right⟩ := increment_pair same (h.skip zero) (g.skip zero)
    refine ⟨_,_,_,p.append l,q.append r,?_,left,right⟩
    rw [List.length_append,downBound]
    omega
  · obtain ⟨j,k,fs,l,r,n,left,right⟩ := advance_pair same h g zero
    obtain ⟨u,w,gs,m,o,size,first,other⟩ := increment_pair same left right
    refine ⟨_,_,_,p.append (l.append m),q.append (r.append o),?_,first,other⟩
    rw [List.length_append,List.length_append,downBound]
    omega

end Crypto.Kzg.BatchInverse.RISCV64
