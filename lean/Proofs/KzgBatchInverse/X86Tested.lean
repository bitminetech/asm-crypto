import Proofs.KzgBatchInverse.X86Scan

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




variable {c d : Context} {s t : Cpu} {i : Nat} {value : Nat}

theorem Cursor.branchFront_public (h : Cursor c i 124 s) (g : Cursor d i 124 t)
    (same : Public c d) (hi : i < c.req.count)
    (ptr : s.regs.get .r14 = (slot c.req.source i).base)
    (ptr' : t.regs.get .r14 = (slot d.req.source i).base)
    (left : residue (view s) (slot c.req.source i).base = value)
    (right : residue (view t) (slot d.req.source i).base = value) :
    parentTrace testForward s = parentTrace testForward t ∧ (parentTrace testForward s).length ≤ 10 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  have eq : s.regs.get .r14 = t.regs.get .r14 := by rw [ptr,ptr',same.req]
  exact frontTest_public s t h.live g.live pc eq

theorem Cursor.branchFront (h : Cursor c i 124 s) (hi : i < c.req.count)
    (ptr : s.regs.get .r14 = (slot c.req.source i).base)

    (val : residue (view s) (slot c.req.source i).base = value) :
    Passed c i (if value = 0 then 197 else 141) s (execute testForward s) (parentTrace testForward s) ∧
      Pointers c i .forward (execute testForward s) := by
  have acc := h.ready.readable (h.layout.source hi)
  rw [← ptr] at acc val
  have eff := test_forward s h.live (by
    rw [h.pc,BitVec.add_assoc]
    exact h.ready.canonical_at 197 (by decide))
  have path : c.Path s (parentTrace testForward s) (execute testForward s) :=
    .main (fragment_replay (scanStart_checked c.adx) h.pc h.ready.code h.ready.rights
      (frontTest_grants s c.auth h.live acc) eff.live)
  have mem := congrArg byteView eff.memory
  refine ⟨⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩,?_⟩
  · exact ⟨eff.live,(eff.stable .rsp (by decide)).trans h.stack,(eff.stable .rbx (by decide)).trans h.dest,
      (eff.stable .rbp (by decide)).trans h.source,(eff.stable .r12 (by decide)).trans h.count,
      (eff.stable .r13 (by decide)).trans h.index⟩
  · change inputValue s = value at val
    rw [eff.pc,h.pc,val,BitVec.add_assoc]
    split <;> rfl
  · exact ⟨(eff.stable .r14 (by decide)).trans ptr,
      fun h => (h rfl).elim⟩

theorem Cursor.branchBack_public (h : Cursor c i 247 s) (g : Cursor d i 247 t)
    (same : Public c d) (hi : i < c.req.count)
    (ptr : s.regs.get .r14 = (slot c.req.source i).base)
    (ptr' : t.regs.get .r14 = (slot d.req.source i).base)
    (left : residue (view s) (slot c.req.source i).base = value)
    (right : residue (view t) (slot d.req.source i).base = value) :
    parentTrace testBack s = parentTrace testBack t ∧ (parentTrace testBack s).length ≤ 10 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  have eq : s.regs.get .r14 = t.regs.get .r14 := by rw [ptr,ptr',same.req]
  exact backTest_public s t h.live g.live pc eq

theorem Cursor.branchBack (h : Cursor c i 247 s) (hi : i < c.req.count)
    (ptr : s.regs.get .r14 = (slot c.req.source i).base)
    (dst : s.regs.get .r15 = (slot c.req.dest i).base)
    (val : residue (view s) (slot c.req.source i).base = value) :
    Passed c i (if value = 0 then 264 else 283) s (execute testBack s) (parentTrace testBack s) ∧
      Addressed c i (execute testBack s) := by
  have acc := h.ready.readable (h.layout.source hi)
  rw [← ptr] at acc val
  have eff := test_back s h.live (by
    rw [h.pc,BitVec.add_assoc]
    exact h.ready.canonical_at 283 (by decide))
  have path : c.Path s (parentTrace testBack s) (execute testBack s) :=
    .main (fragment_replay (scanEnd_checked c.adx) h.pc h.ready.code h.ready.rights
      (backTest_grants s c.auth h.live acc) eff.live)
  have mem := congrArg byteView eff.memory
  refine ⟨⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩,?_⟩
  · exact ⟨eff.live,(eff.stable .rsp (by decide)).trans h.stack,(eff.stable .rbx (by decide)).trans h.dest,
      (eff.stable .rbp (by decide)).trans h.source,(eff.stable .r12 (by decide)).trans h.count,
      (eff.stable .r13 (by decide)).trans h.index⟩
  · change inputValue s = value at val
    rw [eff.pc,h.pc,val,BitVec.add_assoc]
    split <;> rfl
  · exact ⟨(eff.stable .r14 (by decide)).trans ptr,
      (eff.stable .r15 (by decide)).trans dst⟩

end Crypto.Kzg.BatchInverse.X86_64
