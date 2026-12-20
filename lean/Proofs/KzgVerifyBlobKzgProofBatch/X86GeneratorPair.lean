import Proofs.KzgVerifyBlobKzgProofBatch.X86GeneratorMul

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.GeneratorMul
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.BlsG1Double (pointRegion readPoint decode coordinates pointValue)
open Crypto.Kzg.G1Fft (HasPoint)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Bls (G1)
open Crypto.BlsG1Mul.Standard.X86_64 (callerOwned)
open Crypto.X86_64.Linked (LinkedReplay)

structure Effect (ctx : Context) (r : Region) (s t : Cpu) : Prop where
  pc : t.rip = link ctx
  sp : PointArgs.sp t = PointArgs.sp s + 8#64
  frame : ∀ q, r.Contains q → ¬(multiple r).Contains q → (byteView t.mem).cells q = (byteView s.mem).cells q
  value : pointValue (byteView t.mem) (multiple r).base = coordinates (Crypto.BlsG1Mul.reference
    (residue (byteView s.mem) (scalar r).base) (decode (readPoint (byteView s.mem) (tmp r).base)))
  outside : ∀ q, ¬(Crypto.HMACSHA256.stackRegion (s.regs.get .rsp) 1880).Contains q →
    ¬(multiple r).Contains q → (Crypto.X86_64.byteView t.mem).cells q = (Crypto.X86_64.byteView s.mem).cells q
  saved : t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r13 = s.regs.get .r13
  live : t.ms = none

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i n cap : Nat} {s t : Cpu}
    {row : Values}

theorem Effect.result (h : Effect ctx r s t) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r (byteView s.mem) a i row)
    (input : residue (byteView s.mem) (scalar r).base = (-row.y).val)
    (gen : HasPoint (byteView s.mem) (tmp r) G1.generator) :
    Differences.Current v r (byteView t.mem) a i row ∧ HasPoint (byteView t.mem) (multiple r) (product row) :=
  before.multiply ready input gen h.value h.frame

#print axioms Effect.result

namespace Scalar
open Crypto.BlsG1Mul.Standard.X86_64
abbrev Path (ctx : Context) (s : Cpu) (e : Events) (t : Cpu) :=
  LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.family (target ctx)) ctx.auth s e t

theorem Site.effect (h : Site ctx r s)
    (ret : Crypto.BlsG1Mul.Standard.X86_64.Returned s t t)
    (frame : ∀ u, ¬(callerOwned s).Contains u → ¬(pointOutput s).Contains u →
      (byteView t.mem).cells u = (byteView s.mem).cells u)
    (value : pointValue (byteView t.mem) (s.regs.get .rdx) = coordinates (Crypto.BlsG1Mul.reference
      (Crypto.P256.ModMul.X86_64.readLimbs s.mem (s.regs.get .rsi)).value (decode (readPoint (byteView s.mem) (s.regs.get .rdi))))) :
    Effect ctx r s t := by
  rw [Crypto.Kzg.G1Fft.X86_64.Session.Multiply.scalar_value,h.src,h.exp,h.dst] at value
  rw [pointOutput,h.dst] at frame
  exact ⟨ret.pc.trans h.ret,ret.stack,
    fun q hit => frame q (fun bad => h.away q ⟨bad,hit⟩),value,frame,
    ⟨ret.saved 0, ret.saved 1, ret.saved 2, ret.saved 4, ret.saved 5, ret.saved 3⟩, ret.live⟩

theorem Site.pair (h : Site ctx r s) (j : Site ctx r t) (ready : Ready r cap n)
    (sp : PointArgs.sp s = PointArgs.sp t)
    (gen : HasPoint (byteView s.mem) (tmp r) G1.generator)
    (gen' : HasPoint (byteView t.mem) (tmp r) G1.generator) :
    ∃ e u v, List.length e ≤ Crypto.Kzg.G1Fft.X86_64.Session.Multiply.cost ∧
      Path ctx s e u ∧ Path ctx t e v ∧ Effect ctx r s u ∧ Effect ctx r t v := by
  let x := h.child ready gen
  let y := j.child ready gen'
  have first := h.src.trans j.src.symm
  have second := h.exp.trans j.exp.symm
  have dst := h.dst.trans j.dst.symm
  have lk := h.ret.trans j.ret.symm
  have hv : Crypto.BlsG1Mul.Standard.X86_64.ScalarPublic s t := ⟨sp,first,second,dst,lk⟩
  obtain ⟨u,v,e,px,py,ru,rv,len⟩ := Crypto.BlsG1Mul.Standard.X86_64.scalar_serial_pair s t
    x.serial y.serial hv (Crypto.BlsG1Mul.Standard.X86_64.nativeInput s) (Crypto.BlsG1Mul.Standard.X86_64.nativeInput t)
    (Crypto.BlsG1Mul.Standard.X86_64.caller_input x) (Crypto.BlsG1Mul.Standard.X86_64.caller_input y)
  have left := Crypto.BlsG1Mul.Standard.X86_64.linked_weaken
    (Crypto.BlsG1Mul.Standard.X86_64.clipped_subset x.authority
      (Crypto.BlsG1Mul.Standard.X86_64.scopeAt (target ctx) x.cpu) (Crypto.BlsG1Mul.Standard.X86_64.imageAt (target ctx))) px
  have right := Crypto.BlsG1Mul.Standard.X86_64.linked_weaken
    (Crypto.BlsG1Mul.Standard.X86_64.clipped_subset y.authority
      (Crypto.BlsG1Mul.Standard.X86_64.scopeAt (target ctx) y.cpu) (Crypto.BlsG1Mul.Standard.X86_64.imageAt (target ctx))) py
  exact ⟨_,_,_,len.le,left,right,h.effect ru.returned ru.frame ru.value,
    j.effect rv.returned rv.frame rv.value⟩

#print axioms Site.effect
#print axioms Site.pair
end Scalar

namespace ADX
open Crypto.BlsG1Mul.Standard.X86_64.ADX
abbrev Path (ctx : Context) (s : Cpu) (e : Events) (t : Cpu) :=
  LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (target ctx)) ctx.auth s e t

theorem Site.effect (h : Site ctx r s)
    (ret : Crypto.BlsG1Mul.Standard.X86_64.Returned s t t)
    (frame : ∀ u, ¬(callerOwned s).Contains u → ¬(pointOutput s).Contains u →
      (byteView t.mem).cells u = (byteView s.mem).cells u)
    (value : pointValue (byteView t.mem) (s.regs.get .rdx) = coordinates (Crypto.BlsG1Mul.reference
      (Crypto.P256.ModMul.X86_64.readLimbs s.mem (s.regs.get .rsi)).value (decode (readPoint (byteView s.mem) (s.regs.get .rdi))))) :
    Effect ctx r s t := by
  rw [Crypto.Kzg.G1Fft.X86_64.Session.MultiplyADX.scalar_value,h.src,h.exp,h.dst] at value
  rw [pointOutput,h.dst] at frame
  exact ⟨ret.pc.trans h.ret,ret.stack,
    fun q hit => frame q (fun bad => h.away q ⟨bad,hit⟩),value,frame,
    ⟨ret.saved 0, ret.saved 1, ret.saved 2, ret.saved 4, ret.saved 5, ret.saved 3⟩, ret.live⟩

theorem Site.pair (h : Site ctx r s) (j : Site ctx r t) (ready : Ready r cap n)
    (sp : PointArgs.sp s = PointArgs.sp t)
    (gen : HasPoint (byteView s.mem) (tmp r) G1.generator)
    (gen' : HasPoint (byteView t.mem) (tmp r) G1.generator) :
    ∃ e u v, List.length e ≤ Crypto.Kzg.G1Fft.X86_64.Session.MultiplyADX.cost ∧
      Path ctx s e u ∧ Path ctx t e v ∧ Effect ctx r s u ∧ Effect ctx r t v := by
  let x := h.child ready gen
  let y := j.child ready gen'
  have first := h.src.trans j.src.symm
  have second := h.exp.trans j.exp.symm
  have dst := h.dst.trans j.dst.symm
  have lk := h.ret.trans j.ret.symm
  have hv : Crypto.BlsG1Mul.Standard.X86_64.ScalarPublic s t := ⟨sp,first,second,dst,lk⟩
  obtain ⟨u,v,e,px,py,ru,rv,len⟩ := Crypto.BlsG1Mul.Standard.X86_64.ADX.scalar_serial_pair s t
    x.serial y.serial hv (Crypto.BlsG1Mul.Standard.X86_64.ADX.nativeInput s) (Crypto.BlsG1Mul.Standard.X86_64.ADX.nativeInput t)
    (Crypto.BlsG1Mul.Standard.X86_64.ADX.caller_input x) (Crypto.BlsG1Mul.Standard.X86_64.ADX.caller_input y)
  have left := Crypto.BlsG1Mul.Standard.X86_64.linked_weaken
    (Crypto.BlsG1Mul.Standard.X86_64.clipped_subset x.authority
      (Crypto.BlsG1Mul.Standard.X86_64.ADX.scopeAt (target ctx) x.cpu) (Crypto.BlsG1Mul.Standard.X86_64.ADX.imageAt (target ctx))) px
  have right := Crypto.BlsG1Mul.Standard.X86_64.linked_weaken
    (Crypto.BlsG1Mul.Standard.X86_64.clipped_subset y.authority
      (Crypto.BlsG1Mul.Standard.X86_64.ADX.scopeAt (target ctx) y.cpu) (Crypto.BlsG1Mul.Standard.X86_64.ADX.imageAt (target ctx))) py
  exact ⟨_,_,_,len.le,left,right,h.effect ru.returned ru.frame ru.value,
    j.effect rv.returned rv.frame rv.value⟩

#print axioms Site.effect
#print axioms Site.pair
end ADX
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.GeneratorMul
