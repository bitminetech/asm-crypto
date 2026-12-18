import Proofs.BlsAggregate.RISCVStoreCode

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay checkFragment)
open Crypto.BlsAggregate.Image (riscvInstructions riscvOneDelta)
open Crypto.BlsG2Uncompress.RISCV64 (zero_cycle_data zero_keeps_permitted)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsG1Uncompress.RISCV64 (zeroCycle zeroLoop)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_fragment)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_setup_checked (site : ZeroSite) : checkFragment riscvInstructions (zeroOffset site) (zeroSetup site) = true := by
  cases site <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_cycle_checked (site : ZeroSite) : checkFragment riscvInstructions (zeroOffset site + 6) zeroCycle = true := by
  cases site <;> decide +kernel

theorem zero_setup_linked {base : Addr} (site : ZeroSite) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 (zeroOffset site))
    (image : Loaded riscvInstructions base s.mem) (entry : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations (zeroSetup site) s) (execute (zeroSetup site) s) := by
  apply fragment_replay (zero_setup_checked site) pc image entry
  apply DataGrants.no_memory
  cases site <;> decide +kernel

theorem zero_cycle_linked {base : Addr} (site : ZeroSite) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 (zeroOffset site + 6))
    (image : Loaded riscvInstructions base s.mem) (entry : CodeGrants riscvInstructions base s)
    (data : DataGrants zeroCycle s) :
    Replay riscvInstructions base s (observations zeroCycle s) (execute zeroCycle s) :=
  fragment_replay (zero_cycle_checked site) pc image entry data

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_setup_flow (site : ZeroSite) (s t : CPU) (same : PublicFlow [0#5, 2#5] s t) :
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
    (imageS : Loaded riscvInstructions base s.mem) (imageT : Loaded riscvInstructions base t.mem)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 30#5, 7#5] s t)
    (posS : ∀ n < site.words, (zeroLoop s n).pc = base + BitVec.ofNat 64 (zeroOffset site + 6))
    (posT : ∀ n < site.words, (zeroLoop t n).pc = base + BitVec.ofNat 64 (zeroOffset site + 6))
    (dataS : ∀ n < site.words, DataGrants zeroCycle (zeroLoop s n))
    (dataT : ∀ n < site.words, DataGrants zeroCycle (zeroLoop t n))
    (n : Nat) (fits : n ≤ site.words) :
    Replay riscvInstructions base s (zeroEvents s n) (zeroLoop s n) ∧
      Replay riscvInstructions base t (zeroEvents s n) (zeroLoop t n) ∧
      PublicFlow [0#5, 30#5, 7#5] (zeroLoop s n) (zeroLoop t n) := by
  induction n with
  | zero => exact ⟨.nil _, .nil _, same⟩
  | succ n ih =>
    have earlier : n ≤ site.words := by omega
    have bound : n < site.words := by omega
    obtain ⟨frontS, frontT, flow⟩ := ih earlier
    obtain ⟨is, es⟩ := keeps_code frontS imageS entryS
    obtain ⟨it, et⟩ := keeps_code frontT imageT entryT
    have stepS := zero_cycle_linked site (zeroLoop s n) (posS n bound) is es (dataS n bound)
    have stepT := zero_cycle_linked site (zeroLoop t n) (posT n bound) it et (dataT n bound)
    have visible := zero_cycle_flow _ _ flow
    rw [← visible.1] at stepT
    exact ⟨chain frontS stepS, chain frontT stepT, visible.2⟩

theorem zero_loop_positions (site : ZeroSite) (base : Addr) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 (zeroOffset site)) :
    ∀ n < site.words, (zeroLoop (execute (zeroSetup site) s) n).pc = base + BitVec.ofNat 64 (zeroOffset site + 6) := by
  intro n bound
  have effect := zero_prefix site (execute (zeroSetup site) s) (zero_setup_effect site s).count n (by omega)
  rw [effect.2.2.2, if_neg (by omega : n ≠ site.words), zero_setup_pc, pc, BitVec.add_assoc]
  cases site <;> rfl

theorem zero_loop_grants (site : ZeroSite) (s : CPU)
    (write : ∀ n < site.words, (Access.write (site.dest (s.reg 2#5) + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true) :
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
    (imageS : Loaded riscvInstructions base s.mem) (imageT : Loaded riscvInstructions base t.mem)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5] s t)
    (writeS : ∀ n < site.words, (Access.write (site.dest (s.reg 2#5) + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true)
    (writeT : ∀ n < site.words, (Access.write (site.dest (t.reg 2#5) + BitVec.ofNat 64 (8 * n)) .double).permitted t.mem = true) :
    ∃ events, events.length ≤ 100 ∧ Replay riscvInstructions base s events (zeroLoop (execute (zeroSetup site) s) site.words) ∧
      Replay riscvInstructions base t events (zeroLoop (execute (zeroSetup site) t) site.words) := by
  have firstS := zero_setup_linked site s pcS imageS entryS
  have firstT := zero_setup_linked site t pcT imageT entryT
  have visible := zero_setup_flow site s t same
  rw [← visible.1] at firstT
  obtain ⟨is, es⟩ := keeps_code firstS imageS entryS
  obtain ⟨it, et⟩ := keeps_code firstT imageT entryT
  obtain ⟨loopS, loopT, _⟩ := zero_cycle_paired site _ _ is it es et visible.2
    (zero_loop_positions site base s pcS) (zero_loop_positions site base t pcT)
    (zero_loop_grants site s writeS) (zero_loop_grants site t writeT) site.words (Nat.le_refl _)
  exact ⟨observations (zeroSetup site) s ++ zeroEvents (execute (zeroSetup site) s) site.words, (by cases site <;> simp only [List.length_append, ZeroSite.words, ZeroSite.pairs, zeroEvents, List.length_nil, Crypto.AES128CTR.RISCV64.observations_length] <;> decide),
    chain firstS loopS, chain firstT loopT⟩

#print axioms zero_setup_checked
#print axioms zero_cycle_checked
#print axioms zero_setup_linked
#print axioms zero_cycle_linked
#print axioms zero_setup_flow
#print axioms zero_cycle_flow
#print axioms zero_cycle_paired
#print axioms zero_loop_positions
#print axioms zero_loop_grants
#print axioms zero_store_paired

end Crypto.BlsAggregate.RISCV64
