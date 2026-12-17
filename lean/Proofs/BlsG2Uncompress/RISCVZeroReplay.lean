import Proofs.BlsG2Uncompress.RISCVOneReplay
import Proofs.BlsG2Uncompress.RISCVZero

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsG1Uncompress.RISCV64 (zeroCycle zeroLoop)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_fragment)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_setup_checked (site : ZeroSite) : checkFragment (zeroOffset site) (zeroSetup site) = true := by
  cases site <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_cycle_checked (site : ZeroSite) : checkFragment (zeroOffset site + 6) zeroCycle = true := by
  cases site <;> decide +kernel

theorem zero_setup_linked {base : Addr} (site : ZeroSite) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 (zeroOffset site))
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s) :
    Replay base s (observations (zeroSetup site) s) (execute (zeroSetup site) s) := by
  apply fragment_replay (zero_setup_checked site) pc image entry
  apply DataGrants.no_memory
  cases site <;> decide +kernel

theorem zero_cycle_linked {base : Addr} (site : ZeroSite) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 (zeroOffset site + 6))
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (data : DataGrants zeroCycle s) :
    Replay base s (observations zeroCycle s) (execute zeroCycle s) :=
  fragment_replay (zero_cycle_checked site) pc image entry data

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_setup_flow (site : ZeroSite) (s t : CPU) (same : PublicFlow [0#5, 2#5, 18#5] s t) :
    observations (zeroSetup site) s = observations (zeroSetup site) t ∧
      PublicFlow [0#5, 30#5, 7#5] (execute (zeroSetup site) s) (execute (zeroSetup site) t) :=
  public_fragment (ops := zeroSetup site) (selected := [0#5, 30#5, 7#5]) (by cases site <;> decide +kernel) same

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_cycle_flow (s t : CPU) (same : PublicFlow [0#5, 30#5, 7#5] s t) :
    observations zeroCycle s = observations zeroCycle t ∧
      PublicFlow [0#5, 30#5, 7#5] (execute zeroCycle s) (execute zeroCycle t) :=
  public_fragment (ops := zeroCycle) (selected := [0#5, 30#5, 7#5]) (by decide +kernel) same


def zeroEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => zeroEvents s n ++ observations zeroCycle (zeroLoop s n)

theorem zero_cycle_paired {base : Addr} (site : ZeroSite) (s t : CPU)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 30#5, 7#5] s t)
    (posS : ∀ n < site.words, (zeroLoop s n).pc = base + BitVec.ofNat 64 (zeroOffset site + 6))
    (posT : ∀ n < site.words, (zeroLoop t n).pc = base + BitVec.ofNat 64 (zeroOffset site + 6))
    (dataS : ∀ n < site.words, DataGrants zeroCycle (zeroLoop s n))
    (dataT : ∀ n < site.words, DataGrants zeroCycle (zeroLoop t n))
    (n : Nat) (fits : n ≤ site.words) :
    Replay base s (zeroEvents s n) (zeroLoop s n) ∧
      Replay base t (zeroEvents s n) (zeroLoop t n) ∧
      PublicFlow [0#5, 30#5, 7#5] (zeroLoop s n) (zeroLoop t n) := by
  induction n with
  | zero => exact ⟨.nil _, .nil _, same⟩
  | succ n ih =>
    have earlier : n ≤ site.words := by omega
    have bound : n < site.words := by omega
    obtain ⟨frontS, frontT, flow⟩ := ih earlier
    obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
    obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
    have stepS := zero_cycle_linked site (zeroLoop s n) (posS n bound) is es (dataS n bound)
    have stepT := zero_cycle_linked site (zeroLoop t n) (posT n bound) it et (dataT n bound)
    have visible := zero_cycle_flow _ _ flow
    rw [← visible.1] at stepT
    exact ⟨frontS.append stepS, frontT.append stepT, visible.2⟩


theorem zero_setup_pc (site : ZeroSite) (s : CPU) : (execute (zeroSetup site) s).pc = s.pc + 6#64 := by
  simp [zeroSetup, execute, insn, Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance,
    BitVec.add_assoc]

theorem zero_loop_positions (site : ZeroSite) (base : Addr) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 (zeroOffset site)) :
    ∀ n < site.words, (zeroLoop (execute (zeroSetup site) s) n).pc = base + BitVec.ofNat 64 (zeroOffset site + 6) := by
  intro n bound
  have effect := zero_prefix site (execute (zeroSetup site) s) (zero_setup_effect site s).count n (by omega)
  rw [effect.2.2.2, if_neg (by omega : n ≠ site.words), zero_setup_pc, pc, BitVec.add_assoc]
  cases site <;> rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_cycle_data (s : CPU) (write : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants zeroCycle s := by
  simpa (config := {decide := true}) [DataGrants, zeroCycle, Crypto.BlsG1Uncompress.RISCV64.insn, Op.accesses, scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] using write

theorem zero_keeps_permitted (s : CPU) (a : Access) (allowed : a.permitted s.mem = true) (n : Nat) :
    a.permitted (zeroLoop s n).mem = true := by
  induction n with
  | zero => exact allowed
  | succ n ih => exact Crypto.AES128CTR.RISCV64.run_permitted_after zeroCycle (zeroLoop s n) a ih

theorem zero_loop_grants (site : ZeroSite) (s : CPU)
    (write : ∀ n < site.words, (Access.write (site.dest (s.reg 18#5) (s.reg 2#5) + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true) :
    ∀ n < site.words, DataGrants zeroCycle (zeroLoop (execute (zeroSetup site) s) n) := by
  intro n bound
  have ready := zero_setup_effect site s
  have effect := zero_prefix site (execute (zeroSetup site) s) ready.count n (by omega)
  apply zero_cycle_data
  rw [effect.2.1, ready.dest]
  apply zero_keeps_permitted
  rw [ready.memory]
  exact write n bound


theorem zero_store_paired {base : Addr} (site : ZeroSite) (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 (zeroOffset site)) (pcT : t.pc = base + BitVec.ofNat 64 (zeroOffset site))
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 18#5] s t)
    (writeS : ∀ n < site.words, (Access.write (site.dest (s.reg 18#5) (s.reg 2#5) + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true)
    (writeT : ∀ n < site.words, (Access.write (site.dest (t.reg 18#5) (t.reg 2#5) + BitVec.ofNat 64 (8 * n)) .double).permitted t.mem = true) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (zeroLoop (execute (zeroSetup site) s) site.words) ∧
      Replay base t events (zeroLoop (execute (zeroSetup site) t) site.words) := by
  have firstS := zero_setup_linked site s pcS imageS entryS
  have firstT := zero_setup_linked site t pcT imageT entryT
  have visible := zero_setup_flow site s t same
  rw [← visible.1] at firstT
  obtain ⟨is, es⟩ := firstS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := firstT.keeps_code imageT entryT
  obtain ⟨loopS, loopT, _⟩ := zero_cycle_paired site _ _ is it es et visible.2
    (zero_loop_positions site base s pcS) (zero_loop_positions site base t pcT)
    (zero_loop_grants site s writeS) (zero_loop_grants site t writeT) site.words (Nat.le_refl _)
  exact ⟨observations (zeroSetup site) s ++ zeroEvents (execute (zeroSetup site) s) site.words, (by cases site <;> simp only [List.length_append, ZeroSite.words, ZeroSite.pairs, zeroEvents, List.length_nil, Crypto.AES128CTR.RISCV64.observations_length] <;> decide),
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

theorem zero_setup_stack (site : ZeroSite) (s : CPU) : (execute (zeroSetup site) s).reg 2#5 = s.reg 2#5 := by
  cases site <;> simp (config := {decide := true}) [zeroSetup, zeroBase, execute, insn, Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

theorem zero_store_exit (site : ZeroSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (zeroOffset site)) :
    let out := zeroLoop (execute (zeroSetup site) s) site.words
    out.pc = base + BitVec.ofNat 64 (zeroOffset site + 18) ∧ out.reg 2#5 = s.reg 2#5 := by
  have endPc := (zero_prefix site _ (zero_setup_effect site s).count site.words (Nat.le_refl _)).2.2.2
  constructor
  · rw [endPc, if_pos rfl, zero_setup_pc, pc, BitVec.add_assoc, BitVec.add_assoc]
    cases site <;> rfl
  · exact (zero_loop_stack _ site.words).trans (zero_setup_stack site s)

#print axioms zero_setup_checked
#print axioms zero_cycle_checked
#print axioms zero_setup_linked
#print axioms zero_cycle_linked
#print axioms zero_setup_flow
#print axioms zero_cycle_flow
#print axioms zero_cycle_paired
#print axioms zero_setup_pc
#print axioms zero_loop_positions
#print axioms zero_cycle_data
#print axioms zero_keeps_permitted
#print axioms zero_loop_grants
#print axioms zero_store_paired
#print axioms zero_cycle_stack
#print axioms zero_loop_stack
#print axioms zero_setup_stack
#print axioms zero_store_exit

end Crypto.BlsG2Uncompress.RISCV64
