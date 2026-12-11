import Proofs.Ed25519PointEncode.X86SerialChildren

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ObservedByte savedReg)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

theorem NativePath.keepsCode {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (path : NativePath base auth s events out) {image : List (Array UInt8)} {address : Val}
    (grants : CodeAuthority image address auth) (text : loaded image address s) : loaded image address out := by
  induction path with
  | nil => exact text
  | @step u v i data rest live fetch form rights tail ih =>
    apply ih
    intro j fit
    let p := address + BitVec.ofNat 64 j
    obtain ⟨patch, touch, effect, _⟩ := form.memory u.mem live (fun _ _ => rfl)
    have noTouch : ¬patch.touches p := by
      intro hit
      obtain ⟨a, seen, write, inside⟩ := touch p hit
      exact grants.separate _ (grants.code j fit).2 (by simpa only [write, if_true] using (rights.2 a seen p inside).2)
    change UInt8.ofBitVec ((X86.step i u).mem.read p) = _
    rw [effect, patch.frame _ _ noTouch]
    exact text j fit

theorem powerReturnedTail {base : Val} (c : Invocation base) (aligned : PowerAlignment c) {out : Cpu} {events : List Event}
    (ran : NativePath base c.auth (powerEntry c.cpu) events out) (result : (powerCaller c aligned).Result out) :
    FieldTail c (multiplyStage true) out := by
  have point := result.callee ⟨1, by decide⟩
  have output := result.callee ⟨0, by decide⟩
  change out.regs.get .rbp = (powerEntry c.cpu).regs.get .rbp at point
  change out.regs.get .rbx = (powerEntry c.cpu).regs.get .rbx at output
  refine ⟨result.pc.trans (powerReturnWord c),
    ran.keepsCode c.encodingCode (powerEntry_keepsText c c.encodingCode c.code),
    ran.keepsCode c.multiplierCode (powerEntry_keepsText c c.multiplierCode c.multiplier),
    ran.keepsCode c.freezeCode (powerEntry_keepsText c c.freezeCode c.freeze), result.live, ?_, ?_, ?_⟩
  · have sp := result.sp
    change out.regs.get .rsp = (powerEntry c.cpu).regs.get .rsp + 8#64 at sp
    rw [sp, powerEntry_sp]
    bv_omega
  · rw [point, powerEntry_reg c .rbp (by decide), (powerArguments _ (saved_layout c).2.1).point,
      (saved_layout c).2.2.2 .rdi (by decide)]
    rfl
  · rw [output, powerEntry_reg c .rbx (by decide), (powerArguments _ (saved_layout c).2.1).destination,
      (saved_layout c).2.2.2 .rsi (by decide)]
    rfl

def afterMultiply (x : Bool) : FieldStage := if x then .multiplyY else .freezeX

theorem FieldTail.afterMultiply {base : Val} {c : Invocation base} {s out : Cpu} {events : List Event}
    (aligned : PowerAlignment c) (x : Bool) (tail : FieldTail c (multiplyStage x) s)
    (ran : NativePath base c.auth s events out)
    (result : Crypto.Ed25519.FeMul.X86_64.Standard.Result (multiplyCaller aligned x tail) out) :
    FieldTail c (afterMultiply x) out := by
  have view := tail.calledView
  have point := result.regs ⟨1, by decide⟩
  have output := result.regs ⟨0, by decide⟩
  change out.regs.get .rbp = ((multiplyStage x).called s).regs.get .rbp at point
  change out.regs.get .rbx = ((multiplyStage x).called s).regs.get .rbx at output
  have ret := result.returns
  change out.rip = ((multiplyStage x).called s).mem.readSize .q (((multiplyStage x).called s).regs.get .rsp) at ret
  have sp := result.stack
  change out.regs.get .rsp = ((multiplyStage x).called s).regs.get .rsp + 8#64 at sp
  refine ⟨ret.trans (view.returnWord.trans ?_), ran.keepsCode c.encodingCode tail.encoder,
    ran.keepsCode c.multiplierCode tail.multiply, ran.keepsCode c.freezeCode tail.freeze, result.live,
    ?_, point.trans (view.point.trans tail.point), output.trans (view.output.trans tail.destination)⟩
  · cases x <;> rfl
  · rw [sp, view.stack, BitVec.sub_add_cancel, tail.stack]

theorem FieldTail.afterFreezeX {base : Val} {c : Invocation base} {s out : Cpu} {events : List Event}
    (aligned : PowerAlignment c) (tail : FieldTail c (freezeStage true) s) (ran : NativePath base c.auth s events out)
    (result : Crypto.Ed25519.Freeze.X86_64.Standard.Result (freezeCaller aligned true tail) out) :
    FieldTail c (freezeStage false) out := by
  have view := tail.calledView
  have ret := result.returns
  change out.rip = ((freezeStage true).called s).mem.readSize .q (((freezeStage true).called s).regs.get .rsp) at ret
  have sp := result.stack
  change out.regs.get .rsp = ((freezeStage true).called s).regs.get .rsp + 8#64 at sp
  have point := result.regs ⟨1, by decide⟩
  have output := result.regs ⟨0, by decide⟩
  refine ⟨ret.trans view.returnWord, ran.keepsCode c.encodingCode tail.encoder,
    ran.keepsCode c.multiplierCode tail.multiply, ran.keepsCode c.freezeCode tail.freeze, result.live,
    ?_, point.trans (view.point.trans tail.point), output.trans (view.output.trans tail.destination)⟩
  rw [sp, view.stack, BitVec.sub_add_cancel, tail.stack]

theorem FieldTail.afterFreezeY {base : Val} {c : Invocation base} {s out : Cpu} {events : List Event}
    (aligned : PowerAlignment c) (tail : FieldTail c (freezeStage false) s) (ran : NativePath base c.auth s events out)
    (result : Crypto.Ed25519.Freeze.X86_64.Standard.Result (freezeCaller aligned false tail) out) :
    FinishTail c out := by
  have view := tail.calledView
  have ret := result.returns
  change out.rip = ((freezeStage false).called s).mem.readSize .q (((freezeStage false).called s).regs.get .rsp) at ret
  have sp := result.stack
  change out.regs.get .rsp = ((freezeStage false).called s).regs.get .rsp + 8#64 at sp
  have output := result.regs ⟨0, by decide⟩
  refine ⟨ret.trans view.returnWord, ran.keepsCode c.encodingCode tail.encoder, result.live, result.status,
    ?_, output.trans (view.output.trans tail.destination)⟩
  rw [sp, view.stack, BitVec.sub_add_cancel, tail.stack]

end Crypto.Ed25519.PointEncode.X86_64
