import Proofs.Ed25519Verify.RISCV64Cursor

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText observePolyCode)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.BlsFpSqrt.ARM64.Restricted (restricted_scope)
open Crypto.Ed25519.Hash.RISCV64 (PlatformRegister static_register)

def Locals (root s : CPU) : Prop :=
  s.reg 2#5 = root.reg 2#5 - 720#64 ∧ s.reg 8#5 = root.reg 10#5 ∧
  s.reg 9#5 = root.reg 11#5 ∧ s.reg 18#5 = root.reg 12#5 ∧ s.reg 19#5 = root.reg 13#5

def KeepsPlatform (s t : CPU) : Prop := ∀ r, PlatformRegister r → t.reg r = s.reg r

theorem Locals.childReturn {root s t : CPU} (a : Locals root s)
    (sp : t.reg 2#5 = s.reg 2#5)
    (regs : ∀ i : Fin 13, t.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) :
    Locals root t :=
  ⟨sp.trans a.1, (regs ⟨1, by decide⟩).trans a.2.1, (regs ⟨2, by decide⟩).trans a.2.2.1,
    (regs ⟨3, by decide⟩).trans a.2.2.2.1, (regs ⟨4, by decide⟩).trans a.2.2.2.2⟩

private theorem stage_keep (stage : Stage) (s : CPU) (r : Reg)
    (saved : r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 19#5) :
    (stage.enter s).reg r = s.reg r := by
  apply Crypto.Poly1305.RISCV64.execute_keeps_register
  rcases saved with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases stage <;> decide +kernel

structure Dispatch (stage : Stage) (base : Addr) (s out : CPU) : Prop where
  pc : out.pc = base + BitVec.ofNat 64 stage.target
  returnAddress : out.reg 1#5 = base + BitVec.ofNat 64 (stage.site + 4)
  args : (out.reg 10, out.reg 11, out.reg 12) = stage.args s
  hashOutput : stage = .hash → out.reg 13 = s.reg 2 + 384#64
  keep : ∀ r : Reg, r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 19#5 →
    out.reg r = s.reg r

theorem Dispatch.locals {stage base root s out} (d : Dispatch stage base s out) (h : Locals root s) :
    Locals root out :=
  ⟨(d.keep 2 (by decide)).trans h.1, (d.keep 8 (by decide)).trans h.2.1,
    (d.keep 9 (by decide)).trans h.2.2.1, (d.keep 18 (by decide)).trans h.2.2.2.1,
    (d.keep 19 (by decide)).trans h.2.2.2.2⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem stage_run {scope : BorrowScope} {base : Addr} {s : CPU} (stage : Stage)
    (text : CallerText image base extent s)
    (held : ∀ i < extent, scope.protected (base + BitVec.ofNat 64 i))
    (pc : s.pc = base + BitVec.ofNat 64 stage.start) (baseEven : base.toNat % 2 = 0)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ next out, Progress scope env tick m s (observePolyCode stage.code s) next out ∧
      Dispatch stage base s out ∧ (∀ p, scope.protected p → out.mem.read8 p = s.mem.read8 p) := by
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc]
    exact even_add baseEven stage.start (by cases stage <;> decide)
  have path := stage_replay stage (clipText text held) pc even (restricted_scope scope s.mem)
  obtain ⟨next, out, run, newState, sys, owned, opc, regs, bytes⟩ := replayResolved (code := stage.code)
    path env tick m board state
  have op r : out.reg r = (stage.enter s).reg r := by simp only [CPU.reg, Stage.enter, regs]
  have abi := stage_effect stage base s pc
  refine ⟨next, out, ⟨run, newState, sys, owned⟩, ⟨opc.trans abi.pc,
    (op _).trans abi.link, ?_, fun h => (op _).trans (abi.hashOutput h),
    fun r h => (op r).trans (stage_keep stage s r h)⟩, ?_⟩
  · rw [op, op, op, abi.arguments]
  · intro p h
    exact (bytes p h).trans (congrArg (fun mem : Arm64.Memory => mem.read8 p) abi.memory)

end Crypto.Ed25519.Verify.RISCV64
