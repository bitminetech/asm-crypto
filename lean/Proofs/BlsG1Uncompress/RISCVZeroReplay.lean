import Proofs.BlsG1Uncompress.RISCVOneReplay
import Proofs.BlsG1Uncompress.RISCVInfinityZero

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_fragment)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_setup_checked : checkFragment 0xc2 zeroSetup = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_cycle_checked : checkFragment 0xc8 zeroCycle = true := by decide +kernel

theorem zero_setup_linked {base : Addr} (s : CPU) (pc : s.pc = base + 0xc2#64)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s) :
    Replay base s (observations zeroSetup s) (execute zeroSetup s) := by
  apply fragment_replay zero_setup_checked pc image entry
  apply DataGrants.no_memory
  decide +kernel

theorem zero_cycle_linked {base : Addr} (s : CPU) (pc : s.pc = base + 0xc8#64)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (data : DataGrants zeroCycle s) :
    Replay base s (observations zeroCycle s) (execute zeroCycle s) :=
  fragment_replay zero_cycle_checked pc image entry data

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_setup_flow (s t : CPU) (same : PublicFlow [0#5, 18#5] s t) :
    observations zeroSetup s = observations zeroSetup t ∧
      PublicFlow [0#5, 30#5, 7#5] (execute zeroSetup s) (execute zeroSetup t) :=
  public_fragment (ops := zeroSetup) (selected := [0#5, 30#5, 7#5]) (by decide +kernel) same

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_cycle_flow (s t : CPU) (same : PublicFlow [0#5, 30#5, 7#5] s t) :
    observations zeroCycle s = observations zeroCycle t ∧
      PublicFlow [0#5, 30#5, 7#5] (execute zeroCycle s) (execute zeroCycle t) :=
  public_fragment (ops := zeroCycle) (selected := [0#5, 30#5, 7#5]) (by decide +kernel) same


def zeroEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => zeroEvents s n ++ observations zeroCycle (zeroLoop s n)

theorem zero_cycle_paired {base : Addr} (s t : CPU)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 30#5, 7#5] s t)
    (posS : ∀ n < 6, (zeroLoop s n).pc = base + 0xc8#64)
    (posT : ∀ n < 6, (zeroLoop t n).pc = base + 0xc8#64)
    (dataS : ∀ n < 6, DataGrants zeroCycle (zeroLoop s n))
    (dataT : ∀ n < 6, DataGrants zeroCycle (zeroLoop t n))
    (n : Nat) (fits : n ≤ 6) :
    Replay base s (zeroEvents s n) (zeroLoop s n) ∧
      Replay base t (zeroEvents s n) (zeroLoop t n) ∧
      PublicFlow [0#5, 30#5, 7#5] (zeroLoop s n) (zeroLoop t n) := by
  induction n with
  | zero => exact ⟨.nil _, .nil _, same⟩
  | succ n ih =>
    have earlier : n ≤ 6 := by omega
    have bound : n < 6 := by omega
    obtain ⟨frontS, frontT, flow⟩ := ih earlier
    obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
    obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
    have stepS := zero_cycle_linked (zeroLoop s n) (posS n bound) is es (dataS n bound)
    have stepT := zero_cycle_linked (zeroLoop t n) (posT n bound) it et (dataT n bound)
    have visible := zero_cycle_flow _ _ flow
    rw [← visible.1] at stepT
    exact ⟨frontS.append stepS, frontT.append stepT, visible.2⟩


theorem zero_setup_pc (s : CPU) : (execute zeroSetup s).pc = s.pc + 6#64 := by
  simp [zeroSetup, execute, insn, Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance,
    BitVec.add_assoc]

theorem zero_loop_positions (base : Addr) (s : CPU) (pc : s.pc = base + 0xc2#64) :
    ∀ n < 6, (zeroLoop (execute zeroSetup s) n).pc = base + 0xc8#64 := by
  intro n bound
  have effect := zero_prefix (execute zeroSetup s) (zero_setup_effect s).count n (by omega)
  rw [effect.2.2.2, if_neg (by omega : n ≠ 6), zero_setup_pc, pc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_cycle_data (s : CPU) (write : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants zeroCycle s := by
  simpa (config := {decide := true}) [DataGrants, zeroCycle, insn, Op.accesses, scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] using write

theorem zero_keeps_permitted (s : CPU) (a : Access) (allowed : a.permitted s.mem = true) (n : Nat) :
    a.permitted (zeroLoop s n).mem = true := by
  induction n with
  | zero => exact allowed
  | succ n ih => exact Crypto.AES128CTR.RISCV64.run_permitted_after zeroCycle (zeroLoop s n) a ih

theorem zero_loop_grants (s : CPU)
    (write : ∀ n < 6, (Access.write (s.reg 18#5 + 96#64 + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true) :
    ∀ n < 6, DataGrants zeroCycle (zeroLoop (execute zeroSetup s) n) := by
  intro n bound
  have ready := zero_setup_effect s
  have effect := zero_prefix (execute zeroSetup s) ready.count n (by omega)
  apply zero_cycle_data
  rw [effect.2.1, ready.dest]
  apply zero_keeps_permitted
  rw [ready.memory]
  exact write n bound


theorem zero_store_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0xc2#64) (pcT : t.pc = base + 0xc2#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 18#5] s t)
    (writeS : ∀ n < 6, (Access.write (s.reg 18#5 + 96#64 + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true)
    (writeT : ∀ n < 6, (Access.write (t.reg 18#5 + 96#64 + BitVec.ofNat 64 (8 * n)) .double).permitted t.mem = true) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (zeroLoop (execute zeroSetup s) 6) ∧
      Replay base t events (zeroLoop (execute zeroSetup t) 6) := by
  have firstS := zero_setup_linked s pcS imageS entryS
  have firstT := zero_setup_linked t pcT imageT entryT
  have visible := zero_setup_flow s t same
  rw [← visible.1] at firstT
  obtain ⟨is, es⟩ := firstS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := firstT.keeps_code imageT entryT
  obtain ⟨loopS, loopT, _⟩ := zero_cycle_paired _ _ is it es et visible.2
    (zero_loop_positions base s pcS) (zero_loop_positions base t pcT)
    (zero_loop_grants s writeS) (zero_loop_grants t writeT) 6 (by decide)
  exact ⟨observations zeroSetup s ++ zeroEvents (execute zeroSetup s) 6, (by simp only [List.length_append, zeroEvents, List.length_nil, Crypto.AES128CTR.RISCV64.observations_length]; decide),
    firstS.append loopS, firstT.append loopT⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_cycle_stack (s : CPU) : (execute zeroCycle s).reg 2#5 = s.reg 2#5 := by
  change (Crypto.AES128CTR.RISCV64.runDecoded zeroCycle s).reg 2#5 = _
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  decide +kernel

theorem zero_loop_stack (s : CPU) (n : Nat) : (zeroLoop s n).reg 2#5 = s.reg 2#5 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (zero_cycle_stack (zeroLoop s n)).trans ih

theorem zero_setup_stack (s : CPU) : (execute zeroSetup s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [zeroSetup, execute, insn, Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

theorem zero_store_exit (base : Addr) (s : CPU) (pc : s.pc = base + 0xc2#64) :
    (zeroLoop (execute zeroSetup s) 6).pc = base + 0xd4#64 ∧
      (zeroLoop (execute zeroSetup s) 6).reg 2#5 = s.reg 2#5 := by
  have endPc := (zero_prefix (execute zeroSetup s) (zero_setup_effect s).count 6 (by decide)).2.2.2
  constructor
  · rw [endPc, if_pos rfl, zero_setup_pc, pc, BitVec.add_assoc]
    have arithmetic : 194#64 + (6#64 + 12#64) = 212#64 := by decide
    rw [BitVec.add_assoc, arithmetic]
  · exact (zero_loop_stack _ 6).trans (zero_setup_stack s)

end Crypto.BlsG1Uncompress.RISCV64
