import Proofs.KzgFrPow.X86Invocation
import Proofs.KzgFrInverse.X86OneGrants

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrInverse.X86_64
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses data_grants_append execute_append)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted push_grants pushInstruction)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.X86_64 (Event)

def basePrep := copyInputCursors ++ copies
def onePrep := ([locateOne, setAccumulator] ++ copyOne) ++ [setBitIndex]

def initEvents (s : Cpu) : List Event :=
  (publicEvents powerFrame s ++ publicEvents basePrep (savedPowerFrame s)) ++
    publicEvents onePrep (baseCopied s)

theorem Invocation.stack_grant {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (write : Bool) (off width : Nat)
    (fit : off + width ≤ 168) :
    DataPermitted c.authority ⟨write, (totalStack c.cpu).base + BitVec.ofNat 64 off, width⟩ := by
  apply region_data c.authority _ c.stack_extent write _ off width fit
  cases write
  · exact c.stackRead
  · exact c.stackWrite

theorem frame_grants {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (s : Cpu) (start : Nat)
    (fits : start + 48 ≤ 168) (live : s.ms = none)
    (stack : s.regs.get .rsp = (totalStack c.cpu).base + BitVec.ofNat 64 (start + 48))
    (locals : Val) :
    DataGrants c.authority
      ((saveSlots.map pushInstruction) ++ [⟨.bin .sub .q (.reg .rsp) (.imm locals), 4⟩]) s := by
  rw [data_grants_append]
  have atTop : s.regs.get .rsp = ((totalStack c.cpu).base + BitVec.ofNat 64 start) +
      BitVec.ofNat 64 (8 * saveSlots.length) := by
    rw [stack, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  refine ⟨push_grants saveSlots _ s live atTop ?_, ⟨empty_step_grant _ _ _ rfl, trivial⟩⟩
  intro offset inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.stack_grant true (start + offset) 8 (by change offset + 8 ≤ 48 at inside; omega)

set_option maxRecDepth 8192 in
theorem Invocation.power_prefix {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    LinkedReplay base c.authority c.cpu (initEvents c.cpu) (initialized c.cpu) := by
  let e := c.cpu
  let f := savedPowerFrame c.cpu
  let u := baseCopyInput c.cpu
  let v := baseCopied c.cpu
  let w := oneCopyInput c.cpu
  let y := initialized c.cpu
  have args := setup_pointers c.pc c.live
  have entry : e.rip = Wrapper.power.address base + BitVec.ofNat 64 0 := by
    change e.rip = powerBase base + 0#64
    rw [BitVec.add_zero]
    exact args.entryPC
  have code := c.code .power
  have g : DataGrants c.authority powerFrame e :=
    frame_grants c e 120 (by decide) args.entryLive args.entrySP 72
  have save : LinkedReplay base c.authority e (publicEvents powerFrame e) f := by
    have exactFrame : execute powerFrame e = f := power_frame_effect e args.entryLive
    exact exactFrame ▸ fragment_replay power_frame_checked entry code (c.codeAccess .power) g (exactFrame.symm ▸ args.frameLive)
  have baseCode := save.keeps_code (c.codeAccess .power) code
  have fPC : f.rip = Wrapper.power.address base + BitVec.ofNat 64 14 := args.framePC
  have baseTail : DataGrants c.authority copies u := by
    apply copy_grants 4 u args.copiesLive
    · intro i hi
      rw [show u.regs.get .rcx = _ from args.src]
      exact region_data _ _ c.inputExtent false c.inputRead (8 * i) 8 (by change 8 * i + 8 ≤ 32; omega)
    · intro i hi
      rw [show u.regs.get .rdx = _ from args.dst]
      change DataPermitted c.authority ⟨true,
        (totalStack c.cpu).base + BitVec.ofNat 64 80 + BitVec.ofNat 64 (8 * i), 8⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.stack_grant true _ 8 (by omega)
  have baseData : DataGrants c.authority basePrep f := by
    apply (data_grants_append _ _ _ _).mpr
    exact ⟨⟨empty_step_grant _ _ _ rfl, empty_step_grant _ _ _ rfl, empty_step_grant _ _ _ rfl,
      empty_step_grant _ _ _ rfl, trivial⟩, baseTail⟩
  have baseEffect : execute basePrep f = v := by rw [basePrep, execute_append]; rfl
  have vLive : v.ms = none := (copy_effect u args.copiesLive).live
  have baseRun : LinkedReplay base c.authority f (publicEvents basePrep f) v :=
    baseEffect ▸ fragment_replay base_copy_checked fPC baseCode (c.codeAccess .power) baseData (baseEffect.symm ▸ vLive)
  have vPC : v.rip = Wrapper.power.address base + BitVec.ofNat 64 0x54 := by
    change (execute copies u).rip = powerBase base + 0x54#64
    rw [(copy_effect u args.copiesLive).pc, show u.rip = _ from args.copiesPC, BitVec.add_assoc]
    rfl
  have literalCode := baseRun.keeps_code (c.codeAccess .power) baseCode
  have copyGrants : DataGrants c.authority copyOne w := by
    apply copy_one_grants w args.oneLive
    · intro off fit
      change DataPermitted c.authority ⟨false, w.regs.get .rcx + BitVec.ofNat 64 off, 8⟩
      rw [show w.regs.get .rcx = _ from args.oneSrc]
      exact region_data _ _ c.oneExtent false c.oneRead _ 8 fit
    · intro off fit
      change DataPermitted c.authority ⟨true, w.regs.get .rdx + BitVec.ofNat 64 off, 8⟩
      rw [show w.regs.get .rdx = _ from args.oneDst]
      change DataPermitted c.authority ⟨true, (totalStack c.cpu).base + BitVec.ofNat 64 48 + BitVec.ofNat 64 off, 8⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.stack_grant true _ 8 (by omega)
  have tailGrants : DataGrants c.authority onePrep v := by
    rw [onePrep, data_grants_append, data_grants_append]
    exact ⟨⟨⟨empty_step_grant _ _ _ rfl, empty_step_grant _ _ _ rfl, trivial⟩, copyGrants⟩,
      ⟨empty_step_grant _ _ _ rfl, trivial⟩⟩
  have oneEffect : execute onePrep v = y := by
    rw [onePrep, execute_append, execute_append]
    change execute [setBitIndex] (execute copyOne w) = _
    rw [copies_one_effect w args.oneLive]
    rfl
  have tailRun : LinkedReplay base c.authority v (publicEvents onePrep v) y :=
    oneEffect ▸ fragment_replay accumulator_setup_checked vPC literalCode (c.codeAccess .power)
      tailGrants (oneEffect.symm ▸ args.scanLive)
  exact (save.append baseRun).append tailRun

end Crypto.Kzg.FrPow.X86_64
