import Proofs.BlsSkToPk.ARMInput

namespace Crypto.BlsSkToPk.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsSecretKey.ARM64 (pool Reads)
open Crypto.P256.ModAdd.ARM64 (readLimbs WriteBlock)
open Crypto.Kzg.FrSub (modulusWords)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

open Crypto.BlsG1Mul.ARM64.Standard in
def staticMember (base p : Address) : Prop := (∃ image : Image, ∃ offset : Nat,
      offset < (image.program base).code.length ∧
      p = (image.program base).base + BitVec.ofNat 64 offset) ∨
    (⟨base,456⟩ : Region).Contains p ∨
    (∃ image, (BlsG1Double.Standard.ARM64.imageRegion (doubleBase base) image).Contains p) ∨
    (∃ image, (BlsG1Add.Standard.ARM64.imageRegion (addBase base) image).Contains p) ∨
    (∃ op, (BlsG1Double.Standard.ARM64.constantPool (doubleBase base) op).Contains p) ∨
    (∃ op, (BlsG1Add.Standard.ARM64.constantPool (addBase base) op).Contains p) ∨
    (BlsG1Add.Standard.ARM64.onePool (addBase base)).Contains p

def table (base : Address) : Region :=
  ⟨secretBase base + BitVec.ofInt 64 BlsSecretKey.ARM64.modulusOffset, 32⟩

def scopeAt (base : Address) (s : State) : BorrowScope where
  shared p := (⟨base,216⟩ : Region).Contains p ∨
    (BlsSecretKey.ARM64.imageRegion (secretBase base)).Contains p ∨
    (input s).Contains p ∨ (table base).Contains p ∨
    (generatorXY base).Contains p ∨ (oneLiteral base).Contains p ∨
    staticMember (mulBase base) p ∨
    BlsG1Compress.ARM64.codeMember (compressBase base) p ∨
    BlsG1Compress.ARM64.poolMember (compressBase base) p
  exclusive p := (layoutAt s).area.Contains p ∨ (output s).Contains p

open Crypto.BlsG1Compress.ARM64 (AffineConstants signLiteral) in
structure CompressionData (base : Address) (s : State) : Prop where
  aligned : base.toNat % 4 = 0
  validCode : ∀ i, (BlsG1Compress.ARM64.Image.area base i).Valid
  loaded : ∀ i, (BlsG1Compress.ARM64.imageAt base i).CodeLoaded s.mem
  read : ∀ p, BlsG1Compress.ARM64.poolMember base p → s.mem.canRead p 1 = true
  values : AffineConstants base s
  signValid : (signLiteral base).Valid
  signAligned : (signLiteral base).base.toNat % 8 = 0
  modulus : BlsFpNeg.ARM64.readWords s.mem (signLiteral base).base = BlsFpNeg.modulusWords
  inverse : s.mem.read64 ((signLiteral base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

structure Resources (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  loaded : (wrapper base).CodeLoaded s.mem
  entryAligned : base.toNat % 4 = 0
  entryValid : (⟨base,216⟩ : Region).Valid
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  aligned : s.spAligned = true
  space : 2368 ≤ s.sp.toNat
  stackSeparate : ∀ p, (layoutAt s).area.Contains p → ¬ (scopeAt base s).shared p
  stackRead : ∀ p, (layoutAt s).area.Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (layoutAt s).area.Contains p → s.mem.canWrite p 1 = true
  outputValid : (output s).Valid
  outputAligned : (output s).base.toNat % 8 = 0
  outputSeparate : ∀ p, (output s).Contains p → ¬ ((scopeAt base s).shared p ∨ (layoutAt s).area.Contains p)
  outputRead : ∀ p, (output s).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  inputValid : (input s).Valid
  inputAligned : (input s).base.toNat % 8 = 0
  inputRead : ∀ p, (input s).Contains p → s.mem.canRead p 1 = true
  secretLoaded : (BlsSecretKey.ARM64.image (secretBase base)).CodeLoaded s.mem
  secretValid : (BlsSecretKey.ARM64.imageRegion (secretBase base)).Valid
  tableValid : (table base).Valid
  tableAligned : (table base).base.toNat % 8 = 0
  tableRead : ∀ p, (table base).Contains p → s.mem.canRead p 1 = true
  modulus : readLimbs s.mem (table base).base = modulusWords
  xyValid : (generatorXY base).Valid
  oneValid : (oneLiteral base).Valid
  xyRead : ∀ p, (generatorXY base).Contains p → s.mem.canRead p 1 = true
  oneRead : ∀ p, (oneLiteral base).Contains p → s.mem.canRead p 1 = true
  literals : Literals s.mem (generatorXY base).base (oneLiteral base).base
  mulLoaded : (BlsG1Mul.ARM64.Standard.program (mulBase base)).CodeLoaded s.mem
  mulCode : BlsG1Mul.ARM64.Standard.EntryCode (mulBase base) {s with sp := (layoutAt s).low}
  compression : CompressionData (compressBase base) s

variable {base : Address} {s t : State}

theorem Resources.good (r : Resources base s) : (layoutAt s).Good := stack_good s r.space

theorem Resources.inputAway (r : Resources base s) : (input s).Disjoint (layoutAt s).area :=
  fun p hit => r.stackSeparate p hit.2 (.inr (.inr (.inl hit.1)))

theorem Resources.frameAligned (r : Resources base s) : (s.sp - 96#64) &&& 15#64 = 0#64 :=
  BlsG1Double.ARM64.aligned_sub _ 96#64 (beq_iff_eq.mp r.aligned) (by decide)

theorem Resources.writable (r : Resources base s) (i : Fin 12) :
    s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have fits : 2272 + 96 ≤ (layoutAt s).bytes := by change 2272 + 96 ≤ 2368; decide
  have v : (layoutAt s).savedArea.Valid := r.good.extent _ _ fits
  have grant := caller_region_write s.mem _ v
    (fun p h => r.stackWrite p (r.good.inside _ _ fits p h))
    (8 * i.val) 8 (by have bounded := i.isLt; change 8 * i.val + 8 ≤ 96; omega)
  rw [r.good.saved_eq] at grant
  exact grant

theorem Child.events_eq (c : Child) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 c.site) :
    c.events s = [⟨base + BitVec.ofNat 64 c.site,c.receiver base,s.sp,s.sp,[]⟩] := by
  have eff := c.effect base s pc
  change [(⟨s.pc, (c.entered s).pc, s.sp, (c.entered s).sp, []⟩ : InstructionObservation)] = _
  rw [eff.1,eff.2.2.1,pc]

def launchTrace (base sp : Address) :=
  captureEvents base sp ++ [⟨base + 48#64,secretBase base,sp-416#64,sp-416#64,[]⟩]

theorem launch_path (r : Resources base s) :
    LinkedExecution (imageAt base) s (launchTrace base s.sp) (launch base s) := by
  have cap := capture_effect s r.aligned r.frameAligned r.writable
  have run := capture_path r.pc r.loaded r.live r.aligned r.frameAligned r.writable
  have atCall : (runDecoded capture s).pc = base + BitVec.ofNat 64 Child.secret.site := by
    rw [cap.pc,r.pc]; rfl
  have call := Child.secret.replay atCall (run.keeps_code r.loaded) (cap.live.trans r.live)
  rw [Child.events_eq _ base _ atCall,cap.stack] at call
  exact run.append call

end Crypto.BlsSkToPk.ARM64
