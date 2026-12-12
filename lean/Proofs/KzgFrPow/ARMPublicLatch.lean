import Proofs.KzgFrPow.ARMPublicBit

namespace Crypto.Kzg.FrPow.ARM64

open Arm64
open Crypto.Kzg.FrInverse.ARM64 (decrement counter_latch)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)

inductive LatchSite where
  | scan | round

def LatchSite.back : LatchSite → Word
  | .scan => 20
  | .round => 72

def LatchSite.offset : LatchSite → Nat
  | .scan => 0x70
  | .round => 0xc0

def LatchSite.code (site : LatchSite) : List Instr := [decrement, .bCond .GE (-site.back)]

private theorem LatchSite.checked (site : LatchSite) : checkStraightLine powerImage site.offset site.code = true := by
  cases site <;> decide +kernel

theorem LatchSite.paired (site : LatchSite) {base : Word} {s t : State} (i : Fin 256)
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset)
    (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (stack : s.sp = t.sp)
    (indexS : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (indexT : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (loadS : (imageAt base .power).CodeLoaded s.mem) (loadT : (imageAt base .power).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    ∃ events, events.length = 2 ∧ LinkedExecution (imageAt base) s events (runDecoded site.code s) ∧
      LinkedExecution (imageAt base) t events (runDecoded site.code t) := by
  have tailS := (counter_latch s i site.back indexS).2.2.2.trans liveS
  have tailT := (counter_latch t i site.back indexT).2.2.2.trans liveT
  obtain ⟨_, left⟩ := fragment_replay site.checked pcS loadS tailS
  obtain ⟨_, right⟩ := fragment_replay site.checked pcT loadT tailT
  have start : PublicRegisters [21#5] s t := by
    refine ⟨pcS.trans pcT.symm, stack, ?_⟩
    intro r h
    simp only [List.mem_singleton] at h
    subst r
    exact indexS.trans indexT.symm
  have publicCode : checkPublicFragment [21#5] site.code = true := by cases site <;> decide +kernel
  have observations := (replay_public left right start (by intro impossible; contradiction) publicCode).1
  have walkS := replay_linked (imageAt := imageAt base) (routine := Image.power) left (checkStraightLine_permitted site.checked)
  have walkT := replay_linked (imageAt := imageAt base) (routine := Image.power) right (checkStraightLine_permitted site.checked)
  exact ⟨_, left.event_count, walkS, observations.symm ▸ walkT⟩

end Crypto.Kzg.FrPow.ARM64
