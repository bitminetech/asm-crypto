import Proofs.KzgBatchInverse.RISCVSkip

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


variable {c d : Context} {s t b v u w : CPU} {i : Nat} {pre x inv : Fr}
  {es fs : List (List Access)}

theorem Backward.start (h : Backward c i x s t) (nz : encodeValue x ≠ 0) :
    Cursor c i 248 t := by simpa only [if_neg nz] using h.regs

theorem Backward.ptr (h : Backward c i x s t) : Pointers c i .output t :=
  ⟨h.slots.input,fun _ => h.slots.output⟩

theorem Backward.operands (h : Backward c i x s t) (a : (engine c).Up i pre x inv s) :
    ProductSite.Inputs c.req c.frame i .output (view t) pre inv := by
  rw [h.mem]
  exact ⟨a.active,a.prefixValue,a.inverse⟩

structure Emitted (c : Context) (i : Nat) (pre x inv : Fr) (s t : CPU) : Prop where
  regs : Cursor c i 282 t
  ptr : Pointers c i .suffix t
  args : ProductSite.Inputs c.req c.frame i .suffix (view t) inv x
  written : ∃ m, FieldCall c.frame c.frame.product (view s) m (pre * inv) ∧
    Stored (slot c.req.dest i) m (view t) (residue m c.frame.product.base)

theorem Backward.emit (h : Backward c i x s t) (a : (engine c).Up i pre x inv s)
    (mul : Multiplied c i .output pre inv t u) (save : SavedBlock c i 258 .output u w es) :
    Emitted c i pre x inv s w := by
  have effect : FieldCall c.frame c.frame.product (view s) (view u) (pre * inv) := by
    rw [← h.mem];exact mul.effect
  have ok := h.regs.layout.resume (x := x) a.active a.inverse a.inputValue effect save.store
  exact ⟨save.cursor,⟨save.input.trans mul.slots.input,fun _ => save.output.trans (mul.slots.output (by decide))⟩,
    ⟨a.active,ok.1,ok.2⟩,view u,effect,save.store⟩

theorem emit_pair (same : Public c d) (a : (engine c).Up i pre x inv s)
    (z : (engine d).Up i pre x inv b) (h : Backward c i x s t) (g : Backward d i x b v)
    (nz : encodeValue x ≠ 0) :
    ∃ u w, ∃ es : List (List Access), c.Path t es u ∧ d.Path v es w ∧ es.length ≤ 12 + Multiply.cost ∧
      Emitted c i pre x inv s u ∧ Emitted d i pre x inv b w := by
  obtain ⟨u,w,es,p,q,len,l,r⟩ := product_pair (site := .output) same
    (h.start nz) (g.start nz) h.ptr g.ptr (h.operands a) (g.operands z)
  have f : Cursor c i 258 u := l.regs
  have j : Cursor d i 258 w := r.regs
  have dl := l.slots.output (by decide)
  have dr := r.slots.output (by decide)
  have left := f.save (k := .output) a.active (fun _ => dl) (emit_checked c.entry)
  have right := j.save (k := .output) z.active (fun _ => dr) (emit_checked d.entry)
  obtain ⟨eq,n⟩ := f.save_public (k := .output) j same a.active (fun _ => dl) (fun _ => dr)
  have path := right.path
  rw [← eq] at path
  refine ⟨_,_,_,p.append left.path,q.append path,?_,h.emit a l left,g.emit z r right⟩
  rw [List.length_append]
  omega

end Crypto.Kzg.BatchInverse.RISCV64
