import Proofs.BlsG1InSubgroup.X86ResultReplay
import Proofs.BlsG1InSubgroup.FixedRoundBridge

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (write64_cells_outside caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.X86_64 (Event byteView byteView_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents)
open Crypto.ChaCha20.X86_64 (execute)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp

set_option maxRecDepth 16000

def writtenStage (s : Cpu) : Cpu := execute resultCode (execute (Probe.sum.code) s)

def writtenEvents (s : Cpu) : List Event :=
  wrapperEvents Probe.sum.code s ++ wrapperEvents resultCode (execute Probe.sum.code s)

structure Written {adx : Bool} {base : Val} (c : Invocation adx base) (s t : Cpu) : Prop where
  memory : t.mem = s.mem.writeSize .q (c.cpu.regs.get .rsi) (boolWord ((initialPoint c).inSubgroup))
  stack : t.regs.get .rsp = c.cpu.regs.get .rsp - 392#64
  pc : t.rip = base + 634#64
  status : t.regs.get .rax = 0#64
  live : t.ms = none
  savedArea : SavedRegisters c.cpu t
  bits : ∃ p x y : Bool, WordEffect (execute Probe.sum.code s)
    (execute resultBits (execute Probe.sum.code s)) (p || x && y)

attribute [local irreducible] execute

theorem boolean_write {adx : Bool} {base : Val} {c : Invocation adx base} {s : Cpu} {events : List Event}
    (prefixRun : LinkedReplay (linkedFamily adx base) c.clipped c.cpu events s)
    (pos : FieldPosition c s (matchedGate c)) (pc : s.rip = base + 561#64) (image : FieldImage c)
    (values : Realizes base s (afterField (initialPoint c) (multipliedPoint (initialPoint c)) 10)) :
    LinkedReplay (linkedFamily adx base) c.clipped s (writtenEvents s) (writtenStage s) ∧
       Written c s (writtenStage s) := by
  let p := initialPoint c
  let q := multipliedPoint p
  let sum : Fp := p.y * ((q.z * q.z) * q.z) + q.y * ((p.z * p.z) * p.z)
  let u := execute Probe.sum.code s
  obtain ⟨scanned,scan⟩ := probe_replay c prefixRun .sum pc pos.live pos.stack pos.point image.beta
  have value := values (.stack 144 8) (by simp [FieldAddress.aligned,FieldAddress.fixedWindow]) _ (sum_computed p q)
  have zero := probe_zero scan value
  have y : (u.regs.get .rax = 0#64) ↔ FieldOps.isZero sum = true := by
    change ((execute Probe.sum.code s).regs.get .rax = 0#64) ↔ _
    rw [← zero,beq_iff_eq]
  have markerP : Value.trunc .b (u.regs.get .r12) = boolWord p.isInfinity :=
    (congrArg (Value.trunc .b) (scan.saved .r12 (by decide) (by decide))).trans pos.inputInf
  have markerX : Value.trunc .b (u.regs.get .r13) = boolWord (matchedGate c) :=
    (congrArg (Value.trunc .b) (scan.saved .r13 (by decide) (by decide))).trans pos.gating
  have dest : u.regs.get .rbp = c.cpu.regs.get .rsi :=
    (scan.saved .rbp (by decide) (by decide)).trans pos.destination
  have bits := membership_word u scan.live p.isInfinity (matchedGate c) (FieldOps.isZero sum) markerP markerX y
  have effect := result_effect u scan.live p.isInfinity (matchedGate c) (FieldOps.isZero sum) markerP markerX y
  have cursor : u.rip = base + 613#64 := by
    change (execute Probe.sum.code s).rip = _
    rw [scan.pc,pc]
    change base + 561#64 + 8#64 + 44#64 = base + 613#64
    bv_omega
  obtain ⟨_,path,_,seen⟩ := wrapper_replay (checked_result adx) cursor
    (c.image_after (prefixRun.append scanned) .wrapper) (c.code_rights .wrapper)
    (result_data c bits dest) effect.live
  rw [seen] at path
  have membership : (p.isInfinity || (matchedGate c && FieldOps.isZero sum)) = p.inSubgroup := by
    unfold matchedGate xGate sameX
    rw [mul_comm (initialPoint c).x G1.beta]
    exact fixed_round_comparison p c.curve
  refine ⟨scanned.append (lift_wrapper path),⟨?_,?_,?_,effect.status,effect.live,?_,⟨_,_,_,bits⟩⟩⟩
  · change (execute resultCode u).mem = _
    rw [effect.written,dest,scan.memory,membership]
  · change (execute resultCode u).regs.get .rsp = _
    exact effect.stack.trans ((scan.saved .rsp (by decide) (by decide)).trans pos.stack)
  · change (execute resultCode u).rip = _
    rw [effect.pc,cursor]
    bv_omega
  · apply pos.savedArea.after
    intro address inside
    have full := slice_inside _ _ _ c.stackValid (by change 2232+48 ≤ 2288; decide) (by decide) _ inside
    have outside : ¬(outputRegion c.cpu).Contains address := fun h => c.outputStack _ ⟨h,full⟩
    have mem : (writtenStage s).mem = s.mem.writeSize .q (c.cpu.regs.get .rsi) (boolWord p.inSubgroup) :=
      effect.written.trans (by rw [dest,scan.memory,membership])
    rw [mem,byteView_write64]
    exact write64_cells_outside _ _ _ _ (caller_outside_delta _ c.outputValid address outside)

theorem written_public {adx : Bool} {base : Val} {a b : Invocation adx base} {s t : Cpu}
    (wa : Written a s (writtenStage s)) (wb : Written b t (writtenStage t))
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (dest : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
    writtenEvents s = writtenEvents t := by
  have aEffect := Probe.sum.effect s ls
  have bEffect := Probe.sum.effect t lt
  have atResult : (execute Probe.sum.code s).rip = (execute Probe.sum.code t).rip := by
    rw [aEffect.pc,bEffect.pc,pc]
  have sameOut : (execute Probe.sum.code s).regs.get .rbp = (execute Probe.sum.code t).regs.get .rbp := by
    rw [aEffect.saved .rbp (by decide) (by decide),bEffect.saved .rbp (by decide) (by decide),dest]
  obtain ⟨_,_,_,aBits⟩ := wa.bits
  obtain ⟨_,_,_,bBits⟩ := wb.bits
  unfold writtenEvents
  rw [Probe.sum.public_events pc stack ls lt,
    result_public aBits bBits atResult sameOut aEffect.live bEffect.live]

#print axioms boolean_write

end Crypto.BlsG1InSubgroup.X86_64
