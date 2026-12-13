import Proofs.BlsG2Compress.X86ADXBody
import Proofs.BlsG2Compress.OutputMemory

namespace Crypto.BlsG2Compress.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write byteView_read Event savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (read8_write8 caller_region_contains_offset)
open Crypto.BlsG2Compress (outputBytes output_halves)

private theorem write_byte_view (m : Mem) (p v : Val) :
    byteView (m.writeSize .b p v) = (byteView m).write8 p (v.setWidth 8) := by
  simp [Mem.writeSize,Mem.writeN,Size.bytes,byteView_write]

private theorem first_byte (old : UInt8) (infinity sign : Bool) :
    (Value.trunc .b (old.toBitVec.zeroExtend 64 |||
      ((BitVec.ofNat 64 sign.toNat <<< 5) ||| (if infinity then 192#64 else 128#64)))).setWidth 8 =
      (old ||| flags infinity sign).toBitVec := by
  cases infinity <;> cases sign <;>
    simp only [flags,UInt8.toBitVec_or,Value.trunc,Size.mask,Bool.toNat,Bool.false_eq_true,↓reduceIte] <;> bv_kernel

theorem output_affine {base : Val} (c : Invocation base) {s : Cpu} (body : BodyResult c s) :
    outputBytes (byteView s.mem) (output c.cpu).base = quadraticBytes (Crypto.BlsG2Affine.decode (point c.cpu)).toAffine.1 := by
  have hiAddr : (Coefficient.high.destination c.cpu).base = (output c.cpu).base := by
    change (output c.cpu).base + 0#64 = _
    rw [BitVec.add_zero]
  have lowAddr : (Coefficient.low.destination c.cpu).base = (output c.cpu).base + 48#64 := rfl
  have hi := Vector.toList_inj.mp body.high
  have lo := Vector.toList_inj.mp body.low
  rw [hiAddr,limbs_view] at hi
  rw [lowAddr,limbs_view] at lo
  rw [output_halves,hi,lo,quadratic_order]

set_option maxRecDepth 15500 in
theorem result_byte {base : Val} (c : Invocation base) {s : Cpu} (body : BodyResult c s) :
    let p := Crypto.BlsG2Affine.decode (point c.cpu)
    (resultByte s).setWidth 8 = ((quadraticBytes p.toAffine.1)[0] ||| flags p.isInfinity
      (EthLib.Cryptography.Bls.Fp2.signBit p.toAffine.2)).toBitVec := by
  have byte := congrArg (fun v : Vector UInt8 96 => v[0]) (output_affine c body)
  simp only [outputBytes,Vector.getElem_ofFn] at byte
  change UInt8.ofBitVec ((byteView s.mem).read8 ((output c.cpu).base + 0#64)) = _ at byte
  rw [BitVec.add_zero,byteView_read] at byte
  have readOctet (m : Mem) (p : Val) : m.readSize .b p = (m.read p).zeroExtend 64 := by
    simp [Mem.readSize,Mem.readN,Size.bytes]
  have signAt : s.regs.get .rsp + 192#64 = (signArea c.cpu).base := by
    rw [sign_area_eq,show s.regs.get .rsp = _ from body.cursor.stack]
  have octet := congrArg UInt8.toBitVec byte
  change s.mem.read (output c.cpu).base = _ at octet
  unfold resultByte
  rw [body.cursor.output,readOctet,octet,signAt,body.sign,body.mask]
  exact first_byte _ _ _

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem emitted_encoding {base : Val} (c : Invocation base) {s : Cpu} (body : BodyResult c s) :
    outputBytes (byteView (execute emit s).mem) (output c.cpu).base = reference (point c.cpu) := by
  rw [← native_reference (point c.cpu)]
  apply Vector.ext
  intro i bound
  rw [outputBytes,Vector.getElem_ofFn,(emit_effect s body.cursor.live).memory,body.cursor.output,write_byte_view,read8_write8]
  by_cases first : i = 0
  · subst i
    simp [encode,result_byte c body]
  · have away : (output c.cpu).base + BitVec.ofNat 64 i ≠ (output c.cpu).base := by
      intro eq
      have zero : BitVec.ofNat 64 i = 0#64 := by bv_omega
      have n := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)] at n
      exact first n
    rw [if_neg away]
    have before := congrArg (fun v : Vector UInt8 96 => v[i]) (output_affine c body)
    simp only [outputBytes,Vector.getElem_ofFn] at before
    rw [before]
    simp [encode,Vector.getElem_set,Ne.symm first]

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  bytes : outputBytes (byteView out.mem) (output c.cpu).base = reference (point c.cpu)
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (stack c.cpu)
  stackValue : stack out = stack c.cpu + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  live : out.ms = none
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

def tailEvents (s : Cpu) : List Event := wrapperEvents emit s ++ wrapperEvents finish (execute emit s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6700000 in
theorem serial_tail {base : Val} (c : Invocation base) {s : Cpu} (body : BodyResult c s) :
    let mid := execute emit s
    let final := execute finish mid
    LinkedReplay (leaves base) c.authority s (tailEvents s) final ∧
      outputBytes (byteView final.mem) (output c.cpu).base = reference (point c.cpu) ∧ Returned c.cpu mid final := by
  let mid := execute emit s
  have effect := emit_effect s body.cursor.live
  have run := emit_replay c body.cursor (body.context.loaded .wrapper)
  have pc : mid.rip = base+208#64 := by rw [show mid.rip = _ from effect.pc,body.cursor.pc,BitVec.add_assoc]; rfl
  have sp : stack mid = stack c.cpu - 264#64 := effect.stack.trans body.cursor.stack
  have ctx := context_after c body.context (fun p away => run.keeps_unwritable p (fun w => away (c.permissions.write p w)))
  have link : mid.mem.readSize .q (stack c.cpu) = c.cpu.mem.readSize .q (stack c.cpu) := by
    apply Mem.readN_congr _ _ _ 8
    intro i fits
    exact ctx.stable.incoming _ (caller_region_contains_offset _ c.validReturn i fits)
  have stored (p : Val) (inside : (savedArea c.cpu).Contains p) : mid.mem.read p = (pushedMemory c.cpu 6).read p := by
    have apart : ¬(output c.cpu).Contains p := fun h => c.stackOutput p
      ⟨regionSlice_inside _ 1736 48 (frame_valid c) (by decide : 1736+48 ≤ 1784) p inside,h⟩
    have mem : mid.mem = s.mem.writeSize .b (output c.cpu).base (resultByte s) := by
      rw [show mid.mem = _ from effect.memory,body.cursor.output]
    have keep := Crypto.X86_64.MemoryEffect.frame (.write .b (output c.cpu).base (resultByte s)) s.mem p (by
      rintro ⟨i,fit,rfl⟩
      change i < 1 at fit
      have zero := Nat.lt_one_iff.mp fit
      exact apart (by simpa only [zero,BitVec.add_zero] using caller_region_contains_offset _ c.validOutput 0 (by decide : 0 < 96)))
    rw [mem]
    exact keep.trans (body.saved p inside)
  have ready : ReturnReady c mid := ⟨⟨pc,sp,effect.input.trans body.cursor.input,
    effect.output.trans body.cursor.output,effect.live⟩,link,stored⟩
  have final := return_facts c ready
  refine ⟨run.append (finish_replay c ready (ctx.loaded .wrapper)),?_,final⟩
  rw [final.memory]
  exact emitted_encoding c body

theorem tail_public {base : Val} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {s t : Cpu} (left : BodyResult a s) (right : BodyResult b t) : tailEvents s = tailEvents t := by
  have sp : stack s = stack t := by rw [left.cursor.stack,right.cursor.stack,same.stack]
  have pc := left.cursor.pc.trans right.cursor.pc.symm
  have out := left.cursor.output.trans (same.output.trans right.cursor.output.symm)
  have e₁ := emit_effect s left.cursor.live
  have e₂ := emit_effect t right.cursor.live
  rw [tailEvents,tailEvents,emit_events _ left.cursor.live,emit_events _ right.cursor.live,sp,pc,out,
    finish_public (e₁.pc.trans ((congrArg (· + 17#64) pc).trans e₂.pc.symm))
      (e₁.stack.trans (sp.trans e₂.stack.symm)) e₁.live e₂.live]

end Crypto.BlsG2Compress.X86_64.ADX
