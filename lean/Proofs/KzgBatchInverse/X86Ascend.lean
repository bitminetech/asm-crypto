import Proofs.KzgBatchInverse.X86Emit

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


variable {c d : Context} {s t b v u w : Cpu} {i : Nat} {pre x inv : Fr}
  {es fs : List Event}

theorem Backward.zero (h : Backward c i x s t) (e : encodeValue x = 0) :
    Cursor c i 264 t := by simpa only [if_pos e] using h.regs

theorem Backward.finish (h : Backward c i x s t) (a : (engine c).Up i pre x inv s)
    (e : encodeValue x = 0) (r : Cursor c i 220 u)
    (store : Stored (slot c.req.dest i) (view t) (view u) (encodeValue (0 : Fr))) :
    (engine c).Ascended i pre x inv s u := by
  rw [h.mem] at store
  exact ⟨r,Retreat.zero h.regs.layout.toSpace a.active e a.inverse store⟩

theorem skip_pair (same : Public c d) (a : (engine c).Up i pre x inv s)
    (z : (engine d).Up i pre x inv b) (h : Backward c i x s t) (g : Backward d i x b v)
    (zero : encodeValue x = 0) :
    ∃ u w, ∃ es : List Event, c.Path t es u ∧ d.Path v es w ∧ es.length ≤ 6 ∧
      (engine c).Ascended i pre x inv s u ∧ (engine d).Ascended i pre x inv b w := by
  obtain ⟨eq,n⟩ := (h.zero zero).skip_public (g.zero zero) same a.active h.slots g.slots
  obtain ⟨p,r,l⟩ := (h.zero zero).skip a.active h.slots
  obtain ⟨q,o,k⟩ := (g.zero zero).skip z.active g.slots
  rw [← eq] at q
  exact ⟨_,_,_,p,q,n,h.finish a zero r l,g.finish z zero o k⟩

structure Updated (c : Context) (i : Nat) (pre x inv : Fr) (s t : Cpu) : Prop where
  regs : Cursor c i 390 t
  effect : Retreat c.req c.frame i pre x inv (view s) (view t)

theorem Emitted.update (h : Emitted c i pre x inv s t) (nz : encodeValue x ≠ 0)
    (mul : Multiplied c i .suffix inv x t u) (save : SavedBlock c i 351 .inverse u w es) :
    Updated c i pre x inv s w := by
  obtain ⟨m,first,output⟩ := h.written
  exact ⟨save.cursor,Retreat.nonzero h.regs.layout.toSpace h.args.bound nz first output mul.effect save.store⟩

theorem update_pair (same : Public c d) (h : Emitted c i pre x inv s t)
    (g : Emitted d i pre x inv b v) (nz : encodeValue x ≠ 0) :
    ∃ u w, ∃ es : List Event, c.Path t es u ∧ d.Path v es w ∧ es.length ≤ 12 + Multiply.cost ∧
      Updated c i pre x inv s u ∧ Updated d i pre x inv b w := by
  obtain ⟨u,w,es,p,q,len,l,r⟩ := product_pair (site := .suffix) same
    h.regs g.regs h.ptr g.ptr h.args g.args
  have a : Cursor c i 351 u := l.regs
  have z : Cursor d i 351 w := r.regs
  have left := a.save (k := .inverse) h.args.bound (by intro e;cases e) (keepInverse_checked c.adx)
  have right := z.save (k := .inverse) g.args.bound (by intro e;cases e) (keepInverse_checked d.adx)
  obtain ⟨eq,n⟩ := a.save_public (k := .inverse) z same h.args.bound
    (by intro e;cases e) (by intro e;cases e)
  have path := right.path
  rw [← eq] at path
  refine ⟨_,_,_,p.append left.path,q.append path,?_,h.update nz l left,g.update nz r right⟩
  rw [List.length_append]
  omega

theorem Updated.done (h : Updated c i pre x inv s t) (p : Passed c i 220 t u es) :
    (engine c).Ascended i pre x inv s u := by
  refine ⟨p.regs,?_⟩
  change Retreat c.req c.frame i pre x inv (view s) (view u)
  rw [p.mem]
  exact h.effect

theorem resume_pair (same : Public c d) (h : Updated c i pre x inv s t)
    (g : Updated d i pre x inv b v) :
    ∃ u w, ∃ es : List Event, c.Path t es u ∧ d.Path v es w ∧ es.length ≤ 2 ∧
      (engine c).Ascended i pre x inv s u ∧ (engine d).Ascended i pre x inv b w := by
  obtain ⟨eq,n⟩ := h.regs.repeatBack_public g.regs same
  have a := h.regs.repeatBack
  have z := g.regs.repeatBack
  have right := z.path
  rw [← eq] at right
  exact ⟨_,_,_,a.path,right,n,h.done a,g.done z⟩

def upBound := 46 + 2 * Multiply.cost

theorem ascend (same : Public c d) (a : (engine c).Up i pre x inv s)
    (z : (engine d).Up i pre x inv b) :
    ∃ u w, ∃ es : List Event, c.Path s es u ∧ d.Path b es w ∧ es.length ≤ upBound ∧
      (engine c).Ascended i pre x inv s u ∧ (engine d).Ascended i pre x inv b w := by
  obtain ⟨t,v,es,p,q,bound,h,g⟩ := backward_pair same a z
  by_cases zero : encodeValue x = 0
  · obtain ⟨u,w,fs,l,r,n,left,right⟩ := skip_pair same a z h g zero
    refine ⟨_,_,_,p.append l,q.append r,?_,left,right⟩
    rw [List.length_append,upBound]
    omega
  · obtain ⟨j,k,fs,l,r,n,left,right⟩ := emit_pair same a z h g zero
    obtain ⟨u,w,gs,m,o,size,first,other⟩ := update_pair same left right zero
    obtain ⟨_,_,hs,mp,op,bn,la,ra⟩ := resume_pair same first other
    refine ⟨_,_,_,p.append (l.append (m.append mp)),q.append (r.append (o.append op)),?_,la,ra⟩
    rw [List.length_append,List.length_append,List.length_append,upBound]
    omega

theorem steps (same : Public c d) (l : c.req.Valid) (r : d.req.Valid) :
    Traversal.Steps (engine c) (engine d) downBound (6 + turnBound) upBound :=
  ⟨l,r,invert same,descend same,ascend same⟩

end Crypto.Kzg.BatchInverse.X86_64
