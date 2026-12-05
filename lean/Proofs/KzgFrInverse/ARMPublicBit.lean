import Proofs.KzgFrInverse.ARMScan
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters public_transfer)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 8192 in
theorem BitSite.public_test (site : BitSite) {s t : State} {e : ExponentWords} (i : Fin 256)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (ptr : s.readReg64 .x20 = t.readReg64 .x20)
    (countS : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (countT : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (expS : ExponentMemory s e) (expT : ExponentMemory t e)
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    decodedEvents (examineBit ++ [site.instruction]) s = decodedEvents (examineBit ++ [site.instruction]) t := by
  let ss := execute selectWord s
  let tt := execute selectWord t
  let fs := execute fetchWord ss
  let ft := execute fetchWord tt
  have inspectedS : execute shiftWord fs = checkedBitFor e s i.val := bit_effect_for e s i.val i.isLt countS
    (expS.readable i.val i.isLt) (expS.literal i.val i.isLt)
  have inspectedT : execute shiftWord ft = checkedBitFor e t i.val := bit_effect_for e t i.val i.isLt countT
    (expT.readable i.val i.isLt) (expT.literal i.val i.isLt)
  have shifted_status (u : State) : (execute shiftWord u).status = u.status := rfl
  have fetchLiveS : fs.status = .Running :=
    (shifted_status fs).symm.trans ((congrArg State.status inspectedS).trans liveS)
  have fetchLiveT : ft.status = .Running :=
    (shifted_status ft).symm.trans ((congrArg State.status inspectedT).trans liveT)
  have selectLiveS : ss.status = .Running := liveS
  have selectLiveT : tt.status = .Running := liveT
  have regs : PublicRegisters [20#5, 21#5] s t := by
    refine ⟨pc, stack, ?_⟩
    intro r membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl
    · exact ptr
    · exact countS.trans countT.symm
  obtain ⟨selectObs, chosen, _⟩ := public_transfer (outputs := [9#5, 20#5]) (tail := [])
    (i := selectWord) regs (by intro h; contradiction) (by decide +kernel) selectLiveS selectLiveT
  obtain ⟨loadObs, loaded, _⟩ := public_transfer (outputs := []) (tail := [])
    (i := fetchWord) chosen (by intro h; contradiction) (by decide +kernel) fetchLiveS fetchLiveT
  have shiftObs : instructionObservation shiftWord fs = instructionObservation shiftWord ft := by
    change (⟨fs.pc, fs.pc + 4#64, fs.sp, fs.sp, []⟩ : InstructionObservation) =
      ⟨ft.pc, ft.pc + 4#64, ft.sp, ft.sp, []⟩
    rw [loaded.pc, loaded.stack]
  have branchPC : (execute site.instruction (checkedBitFor e s i.val)).pc =
      (execute site.instruction (checkedBitFor e t i.val)).pc := by
    cases site
    · rw [BitSite.instruction, scan_effect_for e _ _ i.isLt, scan_effect_for e _ _ i.isLt, pc]
    · rw [BitSite.instruction, round_test_effect_for e _ _ i.isLt, round_test_effect_for e _ _ i.isLt, pc]
  have branchObs : instructionObservation site.instruction (execute shiftWord fs) =
      instructionObservation site.instruction (execute shiftWord ft) := by
    rw [inspectedS, inspectedT]
    let left := checkedBitFor e s i.val
    let right := checkedBitFor e t i.val
    have data (u : State) : dataAccesses site.instruction u = [] := by cases site <;> rfl
    have sp (u : State) : (execute site.instruction (checkedBitFor e u i.val)).sp = u.sp :=
      (BitSite.frame_for e site u i.val).1.stack
    change (⟨left.pc, (execute site.instruction left).pc, left.sp, (execute site.instruction left).sp,
      dataAccesses site.instruction left⟩ : InstructionObservation) =
      ⟨right.pc, (execute site.instruction right).pc, right.sp, (execute site.instruction right).sp,
        dataAccesses site.instruction right⟩
    rw [data, data, show left.pc = s.pc + 12#64 from rfl, show right.pc = t.pc + 12#64 from rfl,
      pc, branchPC, show left.sp = s.sp from rfl, show right.sp = t.sp from rfl, sp, sp, stack]
  change [instructionObservation selectWord s, instructionObservation fetchWord ss, instructionObservation shiftWord fs,
    instructionObservation site.instruction (execute shiftWord fs)] =
    [instructionObservation selectWord t, instructionObservation fetchWord tt, instructionObservation shiftWord ft,
      instructionObservation site.instruction (execute shiftWord ft)]
  rw [selectObs, loadObs, shiftObs, branchObs]

theorem BitSite.paired_test (site : BitSite) {base : Word} {s t : State} {e : ExponentWords} (i : Fin 256)
    (pcS : s.pc = powerBase base + BitVec.ofNat 64 site.offset)
    (pcT : t.pc = powerBase base + BitVec.ofNat 64 site.offset)
    (loadedS : (imageAt base .power).CodeLoaded s.mem) (loadedT : (imageAt base .power).CodeLoaded t.mem)
    (stack : s.sp = t.sp) (ptr : s.readReg64 .x20 = t.readReg64 .x20)
    (countS : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (countT : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (expS : ExponentMemory s e) (expT : ExponentMemory t e)
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    ∃ events, events.length = 4 ∧ LinkedExecution (imageAt base) s events (testedFor e site s i.val) ∧
      LinkedExecution (imageAt base) t events (testedFor e site t i.val) := by
  obtain ⟨left, _⟩ := site.path_trace_for e pcS loadedS i.isLt countS (expS.readable _ i.isLt) (expS.literal _ i.isLt) liveS
  obtain ⟨right, _⟩ := site.path_trace_for e pcT loadedT i.isLt countT (expT.readable _ i.isLt) (expT.literal _ i.isLt) liveT
  have same := site.public_test i (pcS.trans pcT.symm) stack ptr countS countT expS expT liveS liveT
  have length : (decodedEvents (examineBit ++ [site.instruction]) s).length = 4 := by
    rw [Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl
  exact ⟨_, length, left, same.symm ▸ right⟩

end Crypto.Kzg.FrInverse.ARM64
