import Proofs.BlsG1Compress.RISCVOutput

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append observations_length linear_run_pc runDecoded)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked sized_phase_public)
open Crypto.BlsFp2Sgn0.RISCV64 (execute lift_execute)

private theorem no_operands_public {s t : CPU} {ops : List Op}
    (checked : sizedPhaseChecked 0 [] [] ops = true)
    (straight : Crypto.P256.ModAdd.RISCV64.publicPath ops = true) (same : s.pc = t.pc) :
    observations ops s = observations ops t :=
  sized_phase_public checked straight same (by intro r hit; change r ∈ ([] : List Reg) at hit; simp at hit)

private theorem only_stack {s t : CPU} (stack : s.reg 2#5 = t.reg 2#5) :
    ∀ r ∈ ([2#5] : List Reg), s.reg r = t.reg r := by
  intro r h
  obtain rfl := List.mem_singleton.mp h
  exact stack

private theorem capture_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations capture s = observations capture t := by
  let reserve : Op := insn (.addi 2 2 (-224#64)) 2
  let saves := capture.drop 1
  have split : capture = [reserve] ++ saves := by decide +kernel
  have start : (reserve.step s).pc = (reserve.step t).pc := congrArg (· + 2#64) pc
  have after : (reserve.step s).reg 2#5 = (reserve.step t).reg 2#5 := by
    change ((s.advance 2).put 2#5 (s.reg 2#5 + (-224#64))).reg 2#5 =
      ((t.advance 2).put 2#5 (t.reg 2#5 + (-224#64))).reg 2#5
    simp [Crypto.RISCV64.reg_put, stack]
  have equal := sized_phase_public (s := reserve.step s) (t := reserve.step t)
    (extent := 224) (read := []) (write := [2#5]) (ops := saves) (by decide +kernel)
    (by decide +kernel) start (only_stack after)
  rw [split, observations_append, observations_append]
  change [[.fetch s.pc 2]] ++ observations saves (reserve.step s) =
    [[.fetch t.pc 2]] ++ observations saves (reserve.step t)
  rw [pc, equal]

private theorem scan_body_public {s t : CPU} (pc : s.pc = t.pc) (read : s.reg 29#5 = t.reg 29#5) :
    observations scanBody s = observations scanBody t := by
  simp only [scanBody, insn, observations, Op.step, Op.accesses, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.pc_put,
    Crypto.RISCV64.pc_advance, pc]
  have address : s.reg (29 : Reg) = t.reg (29 : Reg) := read
  rw [address]

private theorem scan_body_effect (s : CPU) :
    Crypto.BlsFp2SignBit.RISCV64.StandardCall.FoldFacts s (execute scanBody s) := by
  rw [show scanBody = Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldStep.map Op.core by decide +kernel, lift_execute]
  exact Crypto.BlsFp2SignBit.RISCV64.StandardCall.fold_step s

set_option maxRecDepth 14000 in
theorem scan_public (n : Nat) {s t : CPU} (pc : s.pc = t.pc)
    (read : s.reg 29#5 = t.reg 29#5) (count : s.reg 7#5 = t.reg 7#5) :
    observations (scanCode n) s = observations (scanCode n) t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have expanded : scanCode (n + 1) = scanBody ++ scanCode n := by
      simp only [scanCode, loopCode, Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldCode, List.replicate_succ,
        List.flatten_cons, List.map_append]
      rfl
    have a := scan_body_effect s
    have b := scan_body_effect t
    have next := ih (by rw [a.pc, b.pc, pc, count]) (a.cursor.trans ((congrArg (· + 8#64) read).trans b.cursor.symm))
      (a.count.trans ((congrArg (· - 1#64) count).trans b.count.symm))
    rw [expanded, observations_append, observations_append, scan_body_public pc read]
    exact congrArg (observations scanBody t ++ ·) next

def headEvents (s : CPU) : List (List Access) :=
  (observations capture s ++ observations scanStart (captured s)) ++
    observations (scanCode 6) (scanReady (captured s)) ++ observations mark (scanned (scanReady (captured s)))

theorem head_public {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    headEvents a.cpu = headEvents b.cpu := by
  have pc : a.cpu.pc = b.cpu.pc := a.atEntry.trans b.atEntry.symm
  have capA := capture_effect a.cpu
  have capB := capture_effect b.cpu
  have capPC : (captured a.cpu).pc = (captured b.cpu).pc := by rw [capA.pc, capB.pc, pc]
  have setupA := scan_prepared (captured a.cpu)
  have setupB := scan_prepared (captured b.cpu)
  have scanPC : (scanReady (captured a.cpu)).pc = (scanReady (captured b.cpu)).pc := by
    rw [setupA.pc, setupB.pc, capPC]
  have scanPtr : (scanReady (captured a.cpu)).reg 29#5 = (scanReady (captured b.cpu)).reg 29#5 := by
    rw [setupA.cursor, setupB.cursor, capA.input, capB.input]
    exact congrArg (· + 96#64) same.input
  have count := setupA.count.trans setupB.count.symm
  have loopA := scan_finished (captured a.cpu)
  have loopB := scan_finished (captured b.cpu)
  have markPC : (scanned (scanReady (captured a.cpu))).pc = (scanned (scanReady (captured b.cpu))).pc := by
    rw [loopA.pc, loopB.pc, scanPC]
  rw [headEvents, headEvents, capture_public pc same.stack,
    no_operands_public (ops := scanStart) (by decide +kernel) (by decide +kernel) capPC,
    scan_public 6 scanPC scanPtr count,
    no_operands_public (ops := mark) (by decide +kernel) (by decide +kernel) markPC]

theorem call_public {s t : CPU} (child : Callee) (pc : s.pc = t.pc) :
    observations child.segment s = observations child.segment t := by
  apply no_operands_public _ _ pc <;> cases child <;> decide +kernel

theorem emit_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) (dst : s.reg 18#5 = t.reg 18#5) :
    observations emit s = observations emit t := by
  simp (config := {decide := true}) [emit, insn, observations, Op.step, Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.pc_put,
    Crypto.RISCV64.pc_advance, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, pc, stack, dst]

theorem finish_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations finish s = observations finish t := by
  let restores := finish.take 14
  let tail := finish.drop 14
  have split : finish = restores ++ tail := (List.take_append_drop 14 finish).symm
  have equal := sized_phase_public (s := s) (t := t) (extent := 224) (read := [2#5]) (write := [])
    (ops := restores) (by decide +kernel) (by decide +kernel) pc (only_stack stack)
  have afterPC : (Crypto.AES128CTR.RISCV64.runDecoded restores s).pc =
      (Crypto.AES128CTR.RISCV64.runDecoded restores t).pc := by
    rw [linear_run_pc _ _ (by decide +kernel), linear_run_pc _ _ (by decide +kernel), pc]
  rw [split, observations_append, observations_append, equal,
    no_operands_public (ops := tail) (by decide +kernel) (by decide +kernel) afterPC]

end Crypto.BlsG1Compress.RISCV64
