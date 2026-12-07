import Proofs.P256PointDouble.X86Copy
import Proofs.P256PointDouble.X86OpenFrame
import Proofs.P256PointDouble.X86Execute

namespace Crypto.P256.PointDouble.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (restored_stack_and_link)
open EthLib.Cryptography.Secp256r1 (Montgomery)

set_option maxRecDepth 17000
set_option maxHeartbeats 8000000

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

theorem stored_coordinates (s : Cpu) (copy : Copied copyOut s (storePoint s) 12) :
    pointAt (storePoint s) (s.regs.get .rbx) = finish (values s) := by
  have out : (destination copyOut (storePoint s)).base = s.regs.get .rbx := by
    change (storePoint s).regs.get .rbx + 0#64 = _
    simpa only [BitVec.add_zero] using copy.registers .rbx (by decide)
  have x := copied_limbs copyOut s (storePoint s) copy 0
  have y := copied_limbs copyOut s (storePoint s) copy 1
  have z := copied_limbs copyOut s (storePoint s) copy 2
  rw [out] at x y z
  unfold pointAt finish values
  have x' : readLimbs (byteView (storePoint s).mem) (s.regs.get .rbx) =
      readLimbs (byteView s.mem) (argumentAddress s 7) := by
    simpa [source, copyOut, argumentAddress, BitVec.add_assoc] using x
  have y' : readLimbs (byteView (storePoint s).mem) (s.regs.get .rbx + 32#64) =
      readLimbs (byteView s.mem) (argumentAddress s 8) := by
    simpa [source, copyOut, argumentAddress, BitVec.add_assoc] using y
  have z' : readLimbs (byteView (storePoint s).mem) (s.regs.get .rbx + 64#64) =
      readLimbs (byteView s.mem) (argumentAddress s 9) := by
    simpa [source, copyOut, argumentAddress, BitVec.add_assoc] using z
  rw [x', y', z']

structure InputPhase (base : Val) (a : Authority) (s : Cpu) : Prop where
  live : s.ms = none
  start : s.rip = base
  code : loaded image base s
  openedCode : loaded image base (openFrame s)
  execution : CodeAuthority image base a
  save : DataGrants a (enter ++ setup) s
  copy : DataGrants a copyInput (openFrame s)
  validInput : (source copyIn (openFrame s)).Valid
  validLocal : (destination copyIn (openFrame s)).Valid
  separate : (destination copyIn (openFrame s)).Disjoint (source copyIn (openFrame s))

structure OutputPhase (base : Val) (a : Authority) (s : Cpu) : Prop where
  code : loaded image base s
  storedCode : loaded image base (storePoint s)
  copy : DataGrants a copyOutput s
  restore : DataGrants a leave (storePoint s)
  sourceValid : (source copyOut s).Valid
  outputValid : (destination copyOut s).Valid
  separate : (destination copyOut s).Disjoint (source copyOut s)
  target : canonical ((storePoint s).mem.readSize .q ((storePoint s).regs.get .rsp + 328#64 + 48#64)) = true

/-- The exact linked parent and leaf instructions realize the doubling
    schedule under the entry, arithmetic, and output phase grants. -/
theorem execute_with_frame_grants {base : Val} {a : Authority} (s : Cpu) (p : Point Montgomery)
    (input : InputPhase base a s)
    (work : ArithmeticGrants base a (List.finRange 34) (loadPoint s))
    (x : values (loadPoint s) 0 = p.x.raw.val)
    (y : values (loadPoint s) 1 = p.y.raw.val)
    (z : values (loadPoint s) 2 = p.z.raw.val)
    (b : values (loadPoint s) 10 = coefficient.raw.val)
    (output : ∀ t, CallSequence base a (List.finRange 34) (loadPoint s) t → OutputPhase base a t) :
    ∃ out events, LinkedReplay (family base) a s events out ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      pointAt out (s.regs.get .rdi) = ⟨(reference p).x.raw.val, (reference p).y.raw.val, (reference p).z.raw.val⟩ := by
  have opened := open_frame_effect s input.live
  obtain ⟨ev1, head⟩ := entry_replay input.start input.code input.execution input.save opened.live
  have inputCopy : Copied copyIn (openFrame s) (loadPoint s) 12 := by
    unfold loadPoint
    rw [← input_copy_shape]
    exact copy_prefix _ _ _ (by decide) opened.live input.validInput input.validLocal input.separate
  have inputPC : (openFrame s).rip = base + 34#64 := opened.pc.trans (congrArg (fun x => x + 34#64) input.start)
  obtain ⟨ev2, copied⟩ := input_replay inputPC input.openedCode input.execution input.copy inputCopy.live
  obtain ⟨t, ev3, arithmetic, body, result⟩ := execute_arithmetic (loadPoint s) p work x y z b
  have lastIndex : (List.finRange 34).getLast? = some (33 : CallIndex) := by decide +kernel
  have exit := call_exit arithmetic (33 : CallIndex) lastIndex
  have exitPC : t.rip = base + 1127#64 := exit.1
  have grants := output t arithmetic
  have outputCopy : Copied copyOut t (storePoint t) 12 := by
    unfold storePoint
    rw [← output_copy_shape]
    exact copy_prefix _ _ _ (by decide) exit.2 grants.sourceValid grants.outputValid grants.separate
  obtain ⟨ev4, wrote⟩ := output_replay exitPC grants.code input.execution grants.copy outputCopy.live
  have closes : (storePoint t).rip = base + 1270#64 := by
    rw [outputCopy.pc, exitPC]
    change base + 1127#64 + 143#64 = base + 1270#64
    bv_omega
  obtain ⟨ev5, ret, effect⟩ :=
    return_replay closes grants.storedCode input.execution grants.restore outputCopy.live grants.target
  have exitFrame := restored_stack_and_link (storePoint t) 328#64 7
  have outputRegs := call_registers arithmetic
  have stack : (storePoint t).regs.get .rsp = s.regs.get .rsp - 376#64 :=
    (outputCopy.registers .rsp (by decide)).trans
      (outputRegs.1.trans ((inputCopy.registers .rsp (by decide)).trans opened.stack))
  have addr : t.regs.get .rbx = s.regs.get .rdi :=
    outputRegs.2.trans ((inputCopy.registers .rbx (by decide)).trans opened.output)
  refine ⟨closeFrame (storePoint t), _, (parent_linked head).append ((parent_linked copied).append
    (body.append ((parent_linked wrote).append (parent_linked ret)))), ?_, ?_⟩
  · unfold closeFrame
    rw [effect, exitFrame.1, stack]
    bv_omega
  · have value := (stored_coordinates t outputCopy).trans result
    rw [addr] at value
    simpa only [closeFrame, pointAt, effect, exitFrame.2.2] using value

end Crypto.P256.PointDouble.X86_64
