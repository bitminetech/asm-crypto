import Proofs.BlsAggregateKeys.X86Session
import Proofs.BlsAggregateKeys.X86Prologue
import Proofs.BlsAggregateKeys.X86Branches
import Proofs.BlsAggregateKeys.X86AddEntry

namespace Crypto.BlsAggregateKeys.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace entrySaved)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

variable {adx : Bool} {base : Val}

theorem Session.saved_eq (s : Session adx base) : (layoutAt s.cpu).savedArea = entrySaved s.cpu := by
  rw [s.res.placed.good.saved_eq];rfl

theorem Session.saved_valid (s : Session adx base) : (entrySaved s.cpu).Valid := by
  rw [← s.saved_eq]
  exact s.res.placed.good.extent _ _ (by change 3000-48+48 ≤ 3000;decide)

theorem Session.saved_inside (s : Session adx base) (p : Val) (h : (entrySaved s.cpu).Contains p) :
    (workStack s.cpu).Contains p := by
  rw [← s.saved_eq] at h
  exact s.res.placed.good.inside _ _ (by change 3000-48+48 ≤ 3000;decide) p h

theorem Session.header_word (s : Session adx base) (i : Nat) (hi : i + 8 ≤ 24) :
    ReadWord s.rights (listBase s.cpu + BitVec.ofNat 64 i) := by
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have v := s.res.placed.input
  have bound : i+j < (header s.cpu).region.bytes := by
    change _ < (header s.cpu).size
    have := v.afterHeader
    have := v.fits
    omega
  exact s.read _ (.inr (.inr (.inl (caller_region_contains_offset _ v.valid _ bound))))

theorem Session.enter (s : Session adx base) :
    s.path s.cpu (parentTrace capture s.cpu) (afterCapture s.cpu) ∧
    Captured s.cpu (afterCapture s.cpu) ∧ Active s (afterCapture s.cpu) := by
  have facts := capture_effect s.cpu (intact _ s.res.placed) s.res.live
    (by rw [s.res.pc];exact s.addr 569 (by decide +kernel))
  have grants := capture_grants s.cpu s.rights s.res.live s.saved_valid
    (fun p h => s.write p (.inl (s.saved_inside p h)))
    (s.header_word 8 (by decide)) (s.header_word 16 (by decide))
  have pc : s.cpu.rip = base + BitVec.ofNat 64 0 := by rw [s.res.pc];simp
  have run := embed_main (adx := adx) (fragment_replay fragments.1 pc s.res.ownCode s.res.code grants facts.live)
  exact ⟨run,facts,⟨_,run⟩,facts.stack,facts.live,by rw [facts.memory];exact Preserves.refl _ _⟩

theorem Session.return_reads (s : Session adx base) {t : Cpu}
    (stack : t.regs.get .rsp = s.cpu.regs.get .rsp - 488#64) :
    ∀ i < 56, canonical (t.regs.get .rsp+440#64+BitVec.ofNat 64 i) = true ∧
      s.rights.readable (t.regs.get .rsp+440#64+BitVec.ofNat 64 i) := by
  intro i hi
  have anchor : t.regs.get .rsp+440#64 = (entrySaved s.cpu).base := by
    change _ = s.cpu.regs.get .rsp-48#64
    rw [stack];bv_omega
  rw [anchor]
  by_cases short : i < 48
  · exact s.read _ (.inl (s.saved_inside _ (caller_region_contains_offset _ s.saved_valid i short)))
  · have pos : (entrySaved s.cpu).base + BitVec.ofNat 64 i =
        s.cpu.regs.get .rsp + BitVec.ofNat 64 (i-48) := by
      have eq : BitVec.ofNat 64 i = 48#64 + BitVec.ofNat 64 (i-48) := by
        rw [← show BitVec.ofNat 64 48 = 48#64 from rfl,← BitVec.ofNat_add,Nat.add_sub_of_le (by omega)]
      change s.cpu.regs.get .rsp-48#64 + _ = _
      rw [eq,← BitVec.add_assoc,BitVec.sub_add_cancel]
    rw [pos]
    exact s.read _ (.inr (.inl (.inl (caller_region_contains_offset _ s.res.linkValid (i-48)
      (by change i-48 < 8;omega)))))

end Crypto.BlsAggregateKeys.X86_64
