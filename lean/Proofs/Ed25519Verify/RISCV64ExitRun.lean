import Proofs.Ed25519Verify.RISCV64FinalReplay

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Poly1305.RISCV64 (Op execute scalar dataEvents savedBase align_link)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText observePolyCode)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restricted_scope)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.Ed25519.Hash.RISCV64 (PlatformRegister static_register)

def Saved (root after : CPU) : Prop :=
  ∀ i : Fin 13, after.mem.read64 (savedBase root + BitVec.ofNat 64 (8 * i.val)) =
    root.reg (frameSlot i.val).register

structure Returned (root final : CPU) (status : Addr) : Prop where
  pc : final.pc = root.reg 1#5
  sp : final.reg 2#5 = root.reg 2#5
  status : final.reg 10#5 = status
  saved : ∀ i : Fin 13, final.reg (frameSlot i.val).register = root.reg (frameSlot i.val).register
  platform : ∀ r, PlatformRegister r → final.reg r = root.reg r

attribute [local irreducible] returned restore

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem exit_value {root s : CPU} {status : Addr}
    (stack : s.reg 2#5 = root.reg 2#5 - 720#64)
    (saved : Saved root s) (code : s.reg 10#5 = status)
    (caller : (root.reg 1#5).toNat % 2 = 0)
    (platform : ∀ r, PlatformRegister r → s.reg r = root.reg r) :
    Returned root (returned s) status := by
  obtain ⟨sp', pc', _, regs⟩ := return_effect s
  have atSave : s.reg 2#5 + 608#64 = savedBase root := by rw [stack, savedBase]; bv_omega
  have link : s.mem.read64 (savedBase root) = root.reg 1#5 := by
    simpa only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] using saved ⟨0, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pc', atSave, link]
    exact align_link _ caller
  · rw [sp', stack]
    exact BitVec.sub_add_cancel _ _
  · have h := Crypto.Poly1305.RISCV64.execute_keeps_register restore s 10#5 (by unfold restore; decide +kernel)
    unfold returned
    exact h.trans code
  · intro i
    have all : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have listed : frameSlot i.val ∈ frameSlots := by
      rw [all]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    rw [regs _ listed, Crypto.Poly1305.RISCV64.frameSlotAddress, Crypto.Poly1305.RISCV64.savedOffset,
      Crypto.HMACSHA256.RISCV64.frameSlot_index i, BitVec.ofNat_add, ← BitVec.add_assoc, atSave]
    exact saved i
  · intro r h
    unfold returned
    exact (static_register restore s r h (by unfold restore; decide +kernel) (by unfold restore; decide +kernel)).trans (platform r h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem return_run {base scope root s status}
    (text : CallerText image base extent s)
    (holds : ∀ i < extent, scope.protected (base + BitVec.ofNat 64 i))
    (pc : s.pc = base + 422#64) (even : s.pc.toNat % 2 = 0)
    (stack : s.reg 2#5 = root.reg 2#5 - 720#64)
    (saved : Saved root s) (code : s.reg 10#5 = status)
    (caller : (root.reg 1#5).toNat % 2 = 0)
    (platform : ∀ r, PlatformRegister r → s.reg r = root.reg r)
    (grants : ∀ a ∈ dataEvents restore (view scope s),
      a.permitted (view scope s).mem = true ∧ RAMWindow a.span.1 a.span.2)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ next out, Progress scope env tick m s (observePolyCode restore s) next out ∧ Returned root out status ∧
      (∀ p, scope.protected p → out.mem.read8 p = s.mem.read8 p) := by
  have path := return_replay (clipText text holds) pc even (restricted_scope scope s.mem) grants
  unfold returned at path
  obtain ⟨next, out, run, after, stable, own, link, regs, bytes⟩ :=
    replayResolved (code := restore) path env tick m board state
  have e := exit_value (root := root) (s := s) stack saved code caller platform
  change out.pc = (Crypto.Poly1305.RISCV64.execute restore s).pc at link
  have reg (r : Reg) : out.reg r = (returned s).reg r := by simp only [CPU.reg, regs, returned]
  refine ⟨next, out, ⟨run, after, stable, own⟩,
    ⟨(show out.pc = (returned s).pc from by unfold returned; exact link).trans e.pc, (reg _).trans e.sp, (reg _).trans e.status, fun i => (reg _).trans (e.saved i),
      fun r h => (reg _).trans (e.platform r h)⟩, ?_⟩
  intro p held
  have mem := (return_effect s).2.2.1
  unfold returned at mem
  exact (bytes p held).trans (congrArg (fun ram : Arm64.Memory => ram.read8 p) mem)

end Crypto.Ed25519.Verify.RISCV64
