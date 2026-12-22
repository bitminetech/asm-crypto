import Proofs.P256PointAdd.X86RCXCopy
import Proofs.P256PointAdd.X86OpenFrame
import Proofs.P256PointAdd.X86Execute

namespace Crypto.P256.PointAdd.X86_64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open X86
open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (restored_stack_and_link)

set_option maxRecDepth 17000
set_option maxHeartbeats 8000000

def loadFirst (s : Cpu) : Cpu := execute copyFirst (openFrame s)

def loadPoint (s : Cpu) : Cpu := execute copyInput (openFrame s)
def storePoint (s : Cpu) : Cpu := execute copyOutput s
def closeFrame (s : Cpu) : Cpu := execute leave s

theorem call_registers {base : Val} {a : Authority} {indices : List CallIndex} {s t : Cpu}
    (run : CallSequence base a indices s t) :
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx := by
  induction run with
  | nil => exact ⟨rfl, rfl⟩
  | cons entry _ _ _ _ _ _ _ effect _ ih =>
    refine ⟨ih.1.trans ?_, ih.2.trans (effect.output.trans entry.parentOutput)⟩
    rw [effect.stack, entry.stack]
    bv_omega

theorem call_exit {base : Val} {a : Authority} {indices : List CallIndex} {s t : Cpu}
    (run : CallSequence base a indices s t) :
    ∀ i, indices.getLast? = some i →
      t.rip = base + BitVec.ofNat 64 (linkOffset i) ∧ t.ms = none := by
  induction run with
  | nil => simp
  | @cons i rest s out _ _ entry _ _ _ _ _ _ _ effect tail ih =>
    intro last lastEq
    cases rest with
    | nil =>
      have same := Option.some.inj lastEq
      cases tail
      subst last
      exact ⟨effect.pc.trans entry.link, effect.live⟩
    | cons next more => exact ih last lastEq

def pointAt (s : Cpu) (p : Val) : Point Nat :=
  ⟨(readLimbs (byteView s.mem) p).value, (readLimbs (byteView s.mem) (p + 32#64)).value,
    (readLimbs (byteView s.mem) (p + 64#64)).value⟩

theorem stored_coordinates (s : Cpu) (copy : RCX.Copied copyOut s (storePoint s) 12) :
    pointAt (storePoint s) (s.regs.get .rbx) = finish (values s) := by
  have out : (RCX.destination copyOut (storePoint s)).base = s.regs.get .rbx := by
    change (storePoint s).regs.get .rbx + 0#64 = _
    simpa only [BitVec.add_zero] using copy.registers .rbx (by decide)
  have x := RCX.copied_limbs copyOut s (storePoint s) copy 0
  have y := RCX.copied_limbs copyOut s (storePoint s) copy 1
  have z := RCX.copied_limbs copyOut s (storePoint s) copy 2
  rw [out] at x y z
  unfold pointAt finish values
  have x' : readLimbs (byteView (storePoint s).mem) (s.regs.get .rbx) =
      readLimbs (byteView s.mem) (argumentAddress s 6) := by
    simpa [RCX.source, copyOut, argumentAddress, BitVec.add_assoc] using x
  have y' : readLimbs (byteView (storePoint s).mem) (s.regs.get .rbx + 32#64) =
      readLimbs (byteView s.mem) (argumentAddress s 7) := by
    simpa [RCX.source, copyOut, argumentAddress, BitVec.add_assoc] using y
  have z' : readLimbs (byteView (storePoint s).mem) (s.regs.get .rbx + 64#64) =
      readLimbs (byteView s.mem) (argumentAddress s 8) := by
    simpa [RCX.source, copyOut, argumentAddress, BitVec.add_assoc] using z
  rw [x', y', z']

structure InputGeometry (s : Cpu) : Prop where
  firstSource : (RCX.source copyIn (openFrame s)).Valid
  firstDestination : (RCX.destination copyIn (openFrame s)).Valid
  firstApart : (RCX.destination copyIn (openFrame s)).Disjoint (RCX.source copyIn (openFrame s))
  secondSource : (RCX.source copyInSecond (openFrame s)).Valid
  secondDestination : (RCX.destination copyInSecond (openFrame s)).Valid
  secondApart : (RCX.destination copyInSecond (openFrame s)).Disjoint (RCX.source copyInSecond (openFrame s))

structure InputsCopied (s : Cpu) : Prop where
  first : RCX.Copied copyIn (openFrame s) (loadFirst s) 12
  second : RCX.Copied copyInSecond (loadFirst s) (loadPoint s) 12

theorem InputsCopied.registers {s : Cpu} (copy : InputsCopied s) (r : GPR) (h : r ≠ .rcx) :
    (loadPoint s).regs.get r = (openFrame s).regs.get r :=
  (copy.second.registers r h).trans (copy.first.registers r h)

theorem InputsCopied.secondSource {s : Cpu} (copy : InputsCopied s) :
    RCX.source copyInSecond (loadFirst s) = RCX.source copyInSecond (openFrame s) := by
  unfold RCX.source
  rw [copy.first.registers _ copyInSecond.notSource]

theorem InputsCopied.secondDestination {s : Cpu} (copy : InputsCopied s) :
    RCX.destination copyInSecond (loadFirst s) = RCX.destination copyInSecond (openFrame s) := by
  unfold RCX.destination
  rw [copy.first.registers _ copyInSecond.notTarget]

theorem InputsCopied.outside {s : Cpu} (copy : InputsCopied s) (geometry : InputGeometry s)
    {p : Val} (first : ¬(RCX.destination copyIn (openFrame s)).Contains p)
    (second : ¬(RCX.destination copyInSecond (openFrame s)).Contains p) :
    (byteView (loadPoint s).mem).cells p = (byteView (openFrame s).mem).cells p := by
  have last := RCX.copied_outside copy.second (copy.secondDestination.symm ▸ geometry.secondDestination)
    (copy.secondDestination.symm ▸ second)
  exact last.trans (RCX.copied_outside copy.first geometry.firstDestination first)

theorem load_point_effect (s : Cpu) (live : (openFrame s).ms = none)
    (geometry : InputGeometry s) : InputsCopied s := by
  have first : RCX.Copied copyIn (openFrame s) (loadFirst s) 12 := by
    unfold loadFirst
    rw [← input_copy_shape]
    exact RCX.copy_prefix _ _ _ (by decide) live geometry.firstSource geometry.firstDestination geometry.firstApart
  have src : RCX.source copyInSecond (loadFirst s) = RCX.source copyInSecond (openFrame s) := by
    unfold RCX.source
    rw [first.registers _ copyInSecond.notSource]
  have dst : RCX.destination copyInSecond (loadFirst s) = RCX.destination copyInSecond (openFrame s) := by
    unfold RCX.destination
    rw [first.registers _ copyInSecond.notTarget]
  refine ⟨first, ?_⟩
  unfold loadPoint copyInput
  rw [execute_append, ← second_copy_shape]
  exact RCX.copy_prefix _ _ _ (by decide) first.live (src.symm ▸ geometry.secondSource)
    (dst.symm ▸ geometry.secondDestination) (src.symm ▸ dst.symm ▸ geometry.secondApart)

structure InputPhase (base : Val) (a : Authority) (s : Cpu) : Prop where
  live : s.ms = none
  start : s.rip = base
  code : loaded image base s
  openedCode : loaded image base (openFrame s)
  execution : CodeAuthority image base a
  save : DataGrants a (enter ++ setup) s
  copy : DataGrants a copyInput (openFrame s)
  geometry : InputGeometry s

structure OutputPhase (base : Val) (a : Authority) (s : Cpu) : Prop where
  code : loaded image base s
  storedCode : loaded image base (storePoint s)
  copy : DataGrants a copyOutput s
  restore : DataGrants a leave (storePoint s)
  sourceValid : (RCX.source copyOut s).Valid
  outputValid : (RCX.destination copyOut s).Valid
  separate : (RCX.destination copyOut s).Disjoint (RCX.source copyOut s)
  target : canonical ((storePoint s).mem.readSize .q ((storePoint s).regs.get .rsp + 456#64 + 48#64)) = true

/-- The exact linked parent and leaf instructions realize the addition
    schedule under the entry, arithmetic, and output phase grants. -/
theorem execute_with_frame_grants {base : Val} {a : Authority} (s : Cpu) (firstPoint secondPoint : Point Montgomery)
    (input : InputPhase base a s)
    (work : ArithmeticGrants base a (List.finRange 43) (loadPoint s))
    (firstX : values (loadPoint s) 0 = firstPoint.x.raw.val)
    (firstY : values (loadPoint s) 1 = firstPoint.y.raw.val)
    (firstZ : values (loadPoint s) 2 = firstPoint.z.raw.val)
    (secondX : values (loadPoint s) 3 = secondPoint.x.raw.val)
    (secondY : values (loadPoint s) 4 = secondPoint.y.raw.val)
    (secondZ : values (loadPoint s) 5 = secondPoint.z.raw.val)
    (b : values (loadPoint s) 14 = coefficient.raw.val)
    (output : ∀ t, CallSequence base a (List.finRange 43) (loadPoint s) t → OutputPhase base a t) :
    ∃ out events, LinkedReplay (family base) a s events out ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      pointAt out (s.regs.get .rdx) = ⟨(reference firstPoint secondPoint).x.raw.val, (reference firstPoint secondPoint).y.raw.val, (reference firstPoint secondPoint).z.raw.val⟩ := by
  have opened := open_frame_effect s input.live
  obtain ⟨ev1, head⟩ := entry_replay input.start input.code input.execution input.save opened.live
  have inputCopy := load_point_effect s opened.live input.geometry
  have inputPC : (openFrame s).rip = base + 34#64 := opened.pc.trans (congrArg (fun x => x + 34#64) input.start)
  obtain ⟨ev2, copied⟩ := input_replay inputPC input.openedCode input.execution input.copy inputCopy.second.live
  obtain ⟨t, ev3, arithmetic, body, result⟩ := execute_arithmetic (loadPoint s) firstPoint secondPoint work firstX firstY firstZ secondX secondY secondZ b
  have lastIndex : (List.finRange 43).getLast? = some (42 : CallIndex) := by decide +kernel
  have exit := call_exit arithmetic (42 : CallIndex) lastIndex
  have exitPC : t.rip = base + 1441#64 := exit.1
  have grants := output t arithmetic
  have outputCopy : RCX.Copied copyOut t (storePoint t) 12 := by
    unfold storePoint
    rw [← output_copy_shape]
    exact RCX.copy_prefix _ _ _ (by decide) exit.2 grants.sourceValid grants.outputValid grants.separate
  obtain ⟨ev4, wrote⟩ := output_replay exitPC grants.code input.execution grants.copy outputCopy.live
  have closes : (storePoint t).rip = base + 1584#64 := by
    rw [outputCopy.pc, exitPC]
    change base + 1441#64 + 143#64 = base + 1584#64
    bv_omega
  obtain ⟨ev5, ret, effect⟩ :=
    return_replay closes grants.storedCode input.execution grants.restore outputCopy.live grants.target
  have exitFrame := restored_stack_and_link (storePoint t) 456#64 7
  have outputRegs := call_registers arithmetic
  have stack : (storePoint t).regs.get .rsp = s.regs.get .rsp - 504#64 :=
    (outputCopy.registers .rsp (by decide)).trans
      (outputRegs.1.trans ((inputCopy.registers .rsp (by decide)).trans opened.stack))
  have addr : t.regs.get .rbx = s.regs.get .rdx :=
    outputRegs.2.trans ((inputCopy.registers .rbx (by decide)).trans opened.output)
  refine ⟨closeFrame (storePoint t), _, (parent_linked head).append ((parent_linked copied).append
    (body.append ((parent_linked wrote).append (parent_linked ret)))), ?_, ?_⟩
  · unfold closeFrame
    rw [effect, exitFrame.1, stack]
    bv_omega
  · have value := (stored_coordinates t outputCopy).trans result
    rw [addr] at value
    simpa only [closeFrame, pointAt, effect, exitFrame.2.2] using value

end Crypto.P256.PointAdd.X86_64
