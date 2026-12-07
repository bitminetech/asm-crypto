import Proofs.Ed25519PublicKey.RISCV64SHAParserAdmission
import Proofs.SHA512Block.RISCV64ScheduleSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem scheduleIteration_data (s : CPU) :
    dataEvents scheduleIteration s =
      [.read (s.reg 25#5 - 16#64) .double, .read (s.reg 25#5 - 120#64) .double,
        .read (s.reg 25#5 - 56#64) .double, .read (s.reg 25#5 - 128#64) .double,
        .write (s.reg 25#5) .double] := by
  let after1 := execute scheduleSigma1 s
  let after0 := execute scheduleSigma0 after1
  have sigma1 : after1.reg 25#5 = s.reg 25#5 :=
    execute_keeps_register scheduleSigma1 s 25#5 rfl
  have sigma0 : after0.reg 25#5 = after1.reg 25#5 :=
    execute_keeps_register scheduleSigma0 after1 25#5 rfl
  have sigmaData1 (u : CPU) : dataEvents scheduleSigma1 u = [.read (u.reg 25#5 - 16#64) .double] := by
    simp [scheduleSigma1, dataEvents, Crypto.SHA512Block.RISCV64.scalar, Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses, BitVec.sub_eq_add_neg]
  have sigmaData0 (u : CPU) : dataEvents scheduleSigma0 u = [.read (u.reg 25#5 - 120#64) .double] := by
    simp [scheduleSigma0, dataEvents, Crypto.SHA512Block.RISCV64.scalar, Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses, BitVec.sub_eq_add_neg]
  have combine (u : CPU) :
      dataEvents scheduleCombine u = [.read (u.reg 25#5 - 56#64) .double,
        .read (u.reg 25#5 - 128#64) .double, .write (u.reg 25#5) .double] := by
    let a := execute (scheduleCombine.take 1) u
    let b := execute (scheduleCombine.take 3) u
    let c := execute (scheduleCombine.take 5) u
    have ha : a.reg 25#5 = u.reg 25#5 := execute_keeps_register (scheduleCombine.take 1) u 25#5 rfl
    have hb : b.reg 25#5 = u.reg 25#5 := execute_keeps_register (scheduleCombine.take 3) u 25#5 rfl
    have hc : c.reg 25#5 = u.reg 25#5 := execute_keeps_register (scheduleCombine.take 5) u 25#5 rfl
    change [Access.read (a.reg 25#5 + (-56#64)) .double, .read (b.reg 25#5 + (-128#64)) .double,
      .write (c.reg 25#5 + 0#64) .double] = _
    rw [ha, hb, hc, BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  have tailEmpty (u : CPU) : dataEvents (scheduleAdvance :: countdownCode 28#5 (-0x66#64)) u = [] := by
    simp [scheduleAdvance, countdownCode, dataEvents, Crypto.SHA512Block.RISCV64.scalar, Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]
  simp only [scheduleIteration, dataEvents_append, tailEmpty, List.append_nil]
  rw [scheduleWordCode, dataEvents_append, dataEvents_append, sigmaData1]
  rw [execute_append, show execute scheduleSigma1 s = after1 from rfl,
    show execute scheduleSigma0 after1 = after0 from rfl]
  rw [sigmaData0, combine, sigma0, sigma1]
  rfl

theorem schedule_exec (n : Nat) (s : CPU) :
    execute (scheduleIterations n) s = runSchedule n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [scheduleIterations, execute_append, runSchedule, ih]

private theorem scheduleLocation (base : Addr) (j k : Nat) (fit : k ≤ j) :
    base + wordOffset j - wordOffset k = base + wordOffset (j - k) := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  simp only [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

set_option maxRecDepth 8192 in
theorem shaSchedule_dataBounds (s : CPU) (n j : Nat) (bound : j + n ≤ 80) (seen : 16 ≤ j)
    (base : Addr) (pointer : s.reg 25#5 = base + wordOffset j) (count : s.reg 28#5 = BitVec.ofNat 64 n)
    (a : Access) (data : a ∈ dataEvents (scheduleIterations n) s) :
    (∃ i < j + n, a = .read (base + wordOffset i) .double) ∨
      (∃ i, j ≤ i ∧ i < j + n ∧ a = .write (base + wordOffset i) .double) := by
  induction n generalizing s j with
  | zero => cases data
  | succ n ih =>
    simp only [scheduleIterations, dataEvents_append, List.mem_append] at data
    rcases data with first | later
    · rw [scheduleIteration_data, pointer] at first
      simp only [List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with rfl | rfl | rfl | rfl | rfl
      · exact .inl ⟨j - 2, by omega, congrArg (fun p => Access.read p .double) (scheduleLocation base j 2 (by omega))⟩
      · exact .inl ⟨j - 15, by omega, congrArg (fun p => Access.read p .double) (scheduleLocation base j 15 (by omega))⟩
      · exact .inl ⟨j - 7, by omega, congrArg (fun p => Access.read p .double) (scheduleLocation base j 7 (by omega))⟩
      · exact .inl ⟨j - 16, by omega, congrArg (fun p => Access.read p .double) (scheduleLocation base j 16 (by omega))⟩
      · exact .inr ⟨j, by omega, by omega, rfl⟩
    · let next := execute scheduleIteration s
      have edge := scheduleIteration_effect s n (by omega) count
      have nextPointer : next.reg 25#5 = base + wordOffset (j + 1) := by
        rw [show next.reg 25#5 = _ from edge.2.1, pointer, wordOffset, wordOffset, BitVec.add_assoc,
          ← BitVec.ofNat_add]
        congr 2
      rcases ih next (j + 1) (by omega) (by omega) nextPointer edge.2.2.1 later with rd | wr
      · obtain ⟨i, small, eq⟩ := rd
        exact .inl ⟨i, by omega, eq⟩
      · obtain ⟨i, low, high, eq⟩ := wr
        exact .inr ⟨i, by omega, by omega, eq⟩

end Crypto.Ed25519.PublicKey.RISCV64
