import Proofs.BlsAggregate.RISCVStoreCode

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay checkFragment)
open Crypto.BlsAggregate.Image (riscvInstructions riscvOneDelta)
open Crypto.BlsG2Uncompress.RISCV64 (one_loop_data copy_keeps_permitted)
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop runCopy)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem one_setup_checked (site : OneSite) : checkFragment riscvInstructions site.offset site.setup = true := by
  cases site <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem one_loop_checked (site : OneSite) : checkFragment riscvInstructions site.loopOffset copyLoop = true := by
  cases site <;> decide +kernel

theorem one_setup_linked {base : Addr} (site : OneSite) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (image : Loaded riscvInstructions base s.mem)
    (entry : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations site.setup s) (execute site.setup s) := by
  apply fragment_replay (one_setup_checked site) pc image entry
  apply DataGrants.no_memory
  cases site <;> decide +kernel

theorem one_loop_linked {base : Addr} (site : OneSite) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.loopOffset) (image : Loaded riscvInstructions base s.mem)
    (entry : CodeGrants riscvInstructions base s) (data : DataGrants copyLoop s) :
    Replay riscvInstructions base s (observations copyLoop s) (execute copyLoop s) :=
  fragment_replay (one_loop_checked site) pc image entry data

def copyEvents (s : CPU) : Nat → List (List Crypto.RISCV64.Access)
  | 0 => []
  | n + 1 => copyEvents s n ++ observations copyLoop (runCopy s n)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem one_loop_paired {base : Addr} (site : OneSite) (s t : CPU)
    (imageS : Loaded riscvInstructions base s.mem) (imageT : Loaded riscvInstructions base t.mem)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 29#5, 30#5, 7#5] s t)
    (posS : ∀ n < 6, (runCopy s n).pc = base + BitVec.ofNat 64 site.loopOffset)
    (posT : ∀ n < 6, (runCopy t n).pc = base + BitVec.ofNat 64 site.loopOffset)
    (dataS : ∀ n < 6, DataGrants copyLoop (runCopy s n))
    (dataT : ∀ n < 6, DataGrants copyLoop (runCopy t n))
    (n : Nat) (fits : n ≤ 6) :
    Replay riscvInstructions base s (copyEvents s n) (runCopy s n) ∧
      Replay riscvInstructions base t (copyEvents s n) (runCopy t n) ∧
      PublicFlow [0#5, 29#5, 30#5, 7#5] (runCopy s n) (runCopy t n) := by
  induction n with
  | zero => exact ⟨.nil _, .nil _, same⟩
  | succ n ih =>
    have before : n ≤ 6 := by omega
    have count : n < 6 := by omega
    obtain ⟨frontS, frontT, flow⟩ := ih before
    obtain ⟨is, es⟩ := keeps_code frontS imageS entryS
    obtain ⟨it, et⟩ := keeps_code frontT imageT entryT
    have stepS := one_loop_linked site (runCopy s n) (posS n count) is es (dataS n count)
    have stepT := one_loop_linked site (runCopy t n) (posT n count) it et (dataT n count)
    have visible :=  public_fragment (ops := copyLoop) (selected := [0#5, 29#5, 30#5, 7#5])
      (by decide +kernel) flow
    rw [← visible.1] at stepT
    exact ⟨chain frontS stepS, chain frontT stepT, visible.2⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem one_setup_flow (site : OneSite) (s t : CPU)
    (same : PublicFlow [0#5, 2#5] s t) :
    observations site.setup s = observations site.setup t ∧
      PublicFlow [0#5, 29#5, 30#5, 7#5] (execute site.setup s) (execute site.setup t) := by
  apply public_fragment (ops := site.setup) (selected := [0#5, 29#5, 30#5, 7#5]) ?_ same
  cases site <;> decide +kernel

theorem one_store_paired {base : Addr} (site : OneSite) (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset) (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (imageS : Loaded riscvInstructions base s.mem) (imageT : Loaded riscvInstructions base t.mem)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5] s t)
    (posS : ∀ n < 6, (runCopy (execute site.setup s) n).pc = base + BitVec.ofNat 64 site.loopOffset)
    (posT : ∀ n < 6, (runCopy (execute site.setup t) n).pc = base + BitVec.ofNat 64 site.loopOffset)
    (dataS : ∀ n < 6, DataGrants copyLoop (runCopy (execute site.setup s) n))
    (dataT : ∀ n < 6, DataGrants copyLoop (runCopy (execute site.setup t) n)) :
    ∃ events, events.length ≤ 100 ∧ Replay riscvInstructions base s events (runCopy (execute site.setup s) 6) ∧
      Replay riscvInstructions base t events (runCopy (execute site.setup t) 6) := by
  have firstS := one_setup_linked site s pcS imageS entryS
  have firstT := one_setup_linked site t pcT imageT entryT
  have flow := one_setup_flow site s t same
  rw [← flow.1] at firstT
  obtain ⟨is, es⟩ := keeps_code firstS imageS entryS
  obtain ⟨it, et⟩ := keeps_code firstT imageT entryT
  obtain ⟨loopS, loopT, _⟩ := one_loop_paired site _ _ is it es et flow.2 posS posT dataS dataT 6 (by decide)
  exact ⟨observations site.setup s ++ copyEvents (execute site.setup s) 6, (by cases site <;> simp only [List.length_append, copyEvents, List.length_nil, Crypto.AES128CTR.RISCV64.observations_length] <;> decide),
    chain firstS loopS, chain firstT loopT⟩


set_option maxRecDepth 20000 in
theorem one_loop_positions (site : OneSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (base + BitVec.ofNat 64 riscvOneDelta.toNat) 6).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (site.destination s) 6).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (site.destination s) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (base + BitVec.ofNat 64 riscvOneDelta.toNat) 6)) :
    ∀ n < 6, (runCopy (execute site.setup s) n).pc = base + BitVec.ofNat 64 site.loopOffset := by
  intro n bound
  let ready := execute site.setup s
  have facts := setup_effect site base s pc
  have destination : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 6).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 6).Valid
    rw [facts.dest]
    exact destValid
  have source : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 6).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 6).Valid
    rw [facts.source]
    exact sourceValid
  have apart : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 6) := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 6)
    rw [facts.dest, facts.source]
    exact separate
  have effect := Crypto.BlsFp2Mul.RISCV64.copy_six ready facts.count destination source (Or.inr apart) n (by omega)
  rw [effect.pc, if_neg (by omega : n ≠ 6)]
  exact one_setup_pc site base s pc


set_option maxRecDepth 20000 in
theorem one_loop_grants (site : OneSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (base + BitVec.ofNat 64 riscvOneDelta.toNat) 6).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (site.destination s) 6).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (site.destination s) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (base + BitVec.ofNat 64 riscvOneDelta.toNat) 6))
    (readable : ∀ n < 6, (Crypto.RISCV64.Access.read
      (base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true)
    (writable : ∀ n < 6, (Crypto.RISCV64.Access.write
      (site.destination s + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true) :
    ∀ n < 6, DataGrants copyLoop (runCopy (execute site.setup s) n) := by
  intro n bound
  let ready := execute site.setup s
  have facts := setup_effect site base s pc
  have destination : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 6).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 6).Valid
    rw [facts.dest]; exact destValid
  have source : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 6).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 6).Valid
    rw [facts.source]; exact sourceValid
  have apart : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 6) := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 6)
    rw [facts.dest, facts.source]; exact separate
  have effect := Crypto.BlsFp2Mul.RISCV64.copy_six ready facts.count destination source (Or.inr apart) n (by omega)
  have src : (runCopy ready n).reg 29#5 = base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 (8 * n) := by
    change Crypto.BlsFp12Conjugate.RISCV64.source (runCopy ready n) = _
    rw [effect.src]
    change ready.reg 29#5 + _ = _
    rw [facts.source]
  have dst : (runCopy ready n).reg 30#5 = site.destination s + BitVec.ofNat 64 (8 * n) := by
    change Crypto.BlsFp12Conjugate.RISCV64.target (runCopy ready n) = _
    rw [effect.dst]
    change ready.reg 30#5 + _ = _
    rw [facts.dest]
  apply one_loop_data
  · rw [src]
    apply copy_keeps_permitted
    rw [facts.memory]
    exact readable n bound
  · rw [dst]
    apply copy_keeps_permitted
    rw [facts.memory]
    exact writable n bound


set_option maxRecDepth 20000 in
theorem one_store_paired_with_words {base : Addr} (site : OneSite) (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset) (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (imageS : Loaded riscvInstructions base s.mem) (imageT : Loaded riscvInstructions base t.mem)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5] s t)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (base + BitVec.ofNat 64 riscvOneDelta.toNat) 6).Valid)
    (destS : (Crypto.BlsFp12Conjugate.copiedRegion (site.destination s) 6).Valid)
    (destT : (Crypto.BlsFp12Conjugate.copiedRegion (site.destination t) 6).Valid)
    (apartS : (Crypto.BlsFp12Conjugate.copiedRegion (site.destination s) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (base + BitVec.ofNat 64 riscvOneDelta.toNat) 6))
    (apartT : (Crypto.BlsFp12Conjugate.copiedRegion (site.destination t) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (base + BitVec.ofNat 64 riscvOneDelta.toNat) 6))
    (readS : ∀ n < 6, (Crypto.RISCV64.Access.read
      (base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true)
    (readT : ∀ n < 6, (Crypto.RISCV64.Access.read
      (base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 (8 * n)) .double).permitted t.mem = true)
    (writeS : ∀ n < 6, (Crypto.RISCV64.Access.write
      (site.destination s + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true)
    (writeT : ∀ n < 6, (Crypto.RISCV64.Access.write
      (site.destination t + BitVec.ofNat 64 (8 * n)) .double).permitted t.mem = true) :
    ∃ events, events.length ≤ 100 ∧ Replay riscvInstructions base s events (runCopy (execute site.setup s) 6) ∧
      Replay riscvInstructions base t events (runCopy (execute site.setup t) 6) := by
  exact one_store_paired site s t pcS pcT imageS imageT entryS entryT same
    (one_loop_positions site base s pcS sourceValid destS apartS)
    (one_loop_positions site base t pcT sourceValid destT apartT)
    (one_loop_grants site base s pcS sourceValid destS apartS readS writeS)
    (one_loop_grants site base t pcT sourceValid destT apartT readT writeT)

#print axioms one_setup_checked
#print axioms one_loop_checked
#print axioms one_setup_linked
#print axioms one_loop_linked
#print axioms one_loop_paired
#print axioms one_setup_flow
#print axioms one_store_paired
#print axioms one_loop_positions
#print axioms one_loop_grants
#print axioms one_store_paired_with_words

end Crypto.BlsAggregate.RISCV64
