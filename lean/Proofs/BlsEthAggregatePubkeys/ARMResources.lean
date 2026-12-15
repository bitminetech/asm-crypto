import Proofs.BlsAggregateKeys.ARMEqual
import Proofs.BlsEthAggregatePubkeys.ARMInput

namespace Crypto.BlsEthAggregatePubkeys.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

def scopeAt (base : Address) (s : State) : BorrowScope where
  shared p := (⟨base,96⟩ : Region).Contains p ∨ (header s).region.Contains p ∨
    (BlsAggregateKeys.ARM64.scopeAt (aggregateBase base) (launch base s)).shared p ∨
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
  entryValid : (⟨base,96⟩ : Region).Valid
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  aligned : s.spAligned = true
  space : 3408 ≤ s.sp.toNat
  stackSeparate : ∀ p, (layoutAt s).area.Contains p → ¬ (scopeAt base s).shared p
  stackRead : ∀ p, (layoutAt s).area.Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (layoutAt s).area.Contains p → s.mem.canWrite p 1 = true
  outputValid : (output s).Valid
  outputAligned : (output s).base.toNat % 8 = 0
  outputSeparate : ∀ p, (output s).Contains p → ¬ ((scopeAt base s).shared p ∨ (layoutAt s).area.Contains p)
  outputRead : ∀ p, (output s).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  inputValid : (header s).Valid
  inputRead : ∀ p, (header s).region.Contains p → s.mem.canRead p 1 = true
  aggregate : BlsAggregateKeys.ARM64.Resources (launch base s)
  compression : CompressionData (compressBase base) s

variable {base : Address} {s t : State}

theorem Resources.good (r : Resources base s) : (layoutAt s).Good := stack_good s r.space

theorem Resources.frameAligned (r : Resources base s) : (s.sp - 96#64) &&& 15#64 = 0#64 :=
  BlsG1Double.ARM64.aligned_sub _ 96#64 (beq_iff_eq.mp r.aligned) (by decide)

theorem Resources.writable (r : Resources base s) (i : Fin 12) :
    s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have fits : 3312 + 96 ≤ (layoutAt s).bytes := by change 3312 + 96 ≤ 3408; decide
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
  captureEvents base sp ++ [⟨base + 40#64,aggregateBase base,sp-240#64,sp-240#64,[]⟩]

theorem launch_path (r : Resources base s) :
    LinkedExecution (imageAt base) s (launchTrace base s.sp) (launch base s) := by
  have cap := capture_effect s r.aligned r.frameAligned r.writable
  have run := capture_path r.pc r.loaded r.live r.aligned r.frameAligned r.writable
  have atCall : (runDecoded capture s).pc = base + BitVec.ofNat 64 Child.aggregate.site := by
    rw [cap.pc,r.pc]; rfl
  have call := Child.aggregate.replay atCall (run.keeps_code r.loaded) (cap.live.trans r.live)
  rw [Child.events_eq _ base _ atCall,cap.stack] at call
  exact run.append call

end Crypto.BlsEthAggregatePubkeys.ARM64
