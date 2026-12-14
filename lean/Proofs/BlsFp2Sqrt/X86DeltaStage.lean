import Proofs.BlsFp2Sqrt.X86DeltaMany

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Mul (fieldRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Inverse.X86_64 (region_access)
open Crypto.ChaCha20.X86_64 (execute)
open EthLib.Cryptography.Bls (Fp)

def deltaInput (s : Cpu) : Fp := if (inputFp s 1).isZero then inputFp s 0 else halfSum s

structure DeltaReady {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  ready : AtCall c 7 out
  input : BodyMemory c out
  tag : Value.trunc .b (out.regs.get .r12) = normTag c.cpu
  numeric : workspace c.cpu out 1 = fromFp (deltaInput c.cpu)

private theorem rights_at {base : Val} {c : Invocation base} {s : Cpu} (p : Pointers c s) :
    DeltaRights c.authority s := by
  have input : s.regs.get .rbp = (coefficient c.cpu 0).base := by
    rw [p.input]
    change (inputArea c.cpu).base = (inputArea c.cpu).base+0#64
    rw [BitVec.add_zero]
  have target : s.regs.get .rsp+48#64 = (slot c.cpu 1).base := pointer_address p (.work 1)
  have src : fieldRegion (s.regs.get .rbp) = coefficient c.cpu 0 := by rw [input]; rfl
  have dst : fieldRegion (s.regs.get .rsp+48#64) = slot c.cpu 1 := by rw [target]; rfl
  refine ⟨src.symm ▸ coefficient_valid c 0,dst.symm ▸ slot_valid c 1,?_,?_⟩
  · rw [src,dst]
    exact fun a h => c.stackInput a ⟨slot_inside c 1 a h.1,coefficient_inside c 0 a h.2⟩
  · intro i small
    have atTarget : s.regs.get .rsp+BitVec.ofNat 64 (48+8 * i) = (slot c.cpu 1).base+BitVec.ofNat 64 (8 * i) := by
      rw [BitVec.ofNat_add,← BitVec.add_assoc,target]
    constructor
    · rw [input]
      exact region_access _ (coefficient_valid c 0) false (fun a h => c.input.read a (coefficient_inside c 0 a h))
        _ _ (by change 8 * i+8 ≤ 48; omega)
    · rw [atTarget]
      exact region_access _ (slot_valid c 1) false (fun a h => c.stackRead a (slot_inside c 1 a h))
        _ _ (by change 8 * i+8 ≤ 48; omega)
    · rw [atTarget]
      exact region_access _ (slot_valid c 1) true (fun a h => c.stackWrite a (slot_inside c 1 a h))
        _ _ (by change 8 * i+8 ≤ 48; omega)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem delta_stage {base : Val} {c : Invocation base} {s : Cpu} (before : Midpoint c s) :
    ∃ trace, let p := scan s
      LinkedReplay (family base) c.authority s trace (execute (deltaRun 6) p) ∧
      DeltaReady c (execute (deltaRun 6) p) ∧
      trace = scanTrace (base+206#64) (inputArea c.cpu).base ++
        deltaTrace (base+233#64) (workArea c.cpu).base (inputArea c.cpu).base 6 := by
  let p := scan s
  let out := execute (deltaRun 6) p
  have head := scan_linked before
  have scanned := scan_effect s before.live
  have ptr : Pointers c p :=
    ⟨(scanned.saved _ (by decide)).trans before.pointers.work, (scanned.saved _ (by decide)).trans before.pointers.input,
      (scanned.saved _ (by decide)).trans before.pointers.output, (scanned.saved _ (by decide)).trans before.pointers.exponent⟩
  have pc : p.rip = base+233#64 := by
    rw [show p.rip = _ from scanned.pc,before.pc,BitVec.add_assoc]
    rfl
  have rights := rights_at ptr
  have stored := delta_many p scanned.live rights 6 (by decide)
  have tail := wrapper_run c delta_image (loaded_wrapper_view ((before.context.advance head).loaded .wrapper))
    (delta_packet pc scanned.live rights 6 (by decide))
  have total := head.append tail
  have changed : byteView out.mem = deltaMemory p 6 := stored.memory
  have outside (addr : Val) (held : ¬(slot c.cpu 1).Contains addr) : out.mem.read addr = s.mem.read addr := by
    rw [← byteView_read out.mem addr,← byteView_read s.mem addr]
    apply read8_of_cell
    rw [changed,deltaMemory,show p.regs.get .rsp+48#64 = (slot c.cpu 1).base from pointer_address ptr (.work 1),scanned.memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 6 addr (caller_outside_delta _ (slot_valid c 1) addr held)
  have stable : BodyMemory c out :=
    ⟨fun addr held => (outside addr (fun w => c.stackInput addr ⟨slot_inside c 1 addr w,held⟩)).trans (before.input.input addr held),
      fun addr child slots => (outside addr (slots 1)).trans (before.input.frame addr child slots)⟩
  have check : p.flags.zf = true ↔ (inputFp c.cpu 1).isZero = true := by
    have test := scanned.zero
    have src : s.regs.get .rbp+48#64 = (coefficient c.cpu 1).base := by rw [before.pointers.input]; rfl
    rw [src,input_at before.input 1,zero_value] at test
    exact test
  have addr : p.regs.get .rsp+48#64 = (slot c.cpu 1).base := pointer_address ptr (.work 1)
  have numeric : workspace c.cpu out 1 = fromFp (deltaInput c.cpu) := by
    unfold workspace
    change (Crypto.BlsFpNeg.X86_64.memoryWords out (slot c.cpu 1).base).value = _
    rw [Crypto.BlsFp2Square.X86_64.words_view,changed,← addr,delta_value,scanned.memory,ptr.input,deltaInput]
    by_cases real : (inputFp c.cpu 1).isZero = true
    · rw [if_pos real,if_pos (check.mpr real)]
      have value := input_at before.input 0
      change (Crypto.BlsFpNeg.X86_64.memoryWords s ((inputArea c.cpu).base+0#64)).value = _ at value
      rwa [BitVec.add_zero,Crypto.BlsFp2Square.X86_64.words_view] at value
    · rw [if_neg real,if_neg (fun h => real (check.mp h)),addr]
      convert before.value using 1
      exact (congrArg Crypto.BlsFpNeg.Words.value (Crypto.BlsFp2Square.X86_64.words_view s _)).symm
  have tag := (congrArg (Value.trunc .b) ((stored.registers .r12 (by decide) (by decide)).trans (scanned.saved _ (by decide)))).trans before.tag
  have pos : out.rip = base+BitVec.ofNat 64 (site 7).start := by
    rw [stored.pc,pc,BitVec.add_assoc]
    rfl
  refine ⟨_,total,⟨⟨pos,stored.live,?_,before.context.advance total⟩,stable,tag,numeric⟩,?_⟩
  · exact ⟨(stored.registers _ (by decide) (by decide)).trans ptr.work,
      (stored.registers _ (by decide) (by decide)).trans ptr.input,
      (stored.registers _ (by decide) (by decide)).trans ptr.output,
      (stored.registers _ (by decide) (by decide)).trans ptr.exponent⟩
  · rw [before.pc,before.pointers.input,pc,ptr.work,ptr.input]

theorem delta_pair {base : Val} {c d : Invocation base} (pub : SamePublic c d) {s t : Cpu}
    (left : Midpoint c s) (right : Midpoint d t) :
    ∃ x y trace, trace.length ≤ 32 ∧ LinkedReplay (family base) c.authority s trace x ∧ LinkedReplay (family base) d.authority t trace y ∧
      DeltaReady c x ∧ DeltaReady d y := by
  obtain ⟨a,pathS,resultS,traceS⟩ := delta_stage left
  obtain ⟨b,pathT,resultT,traceT⟩ := delta_stage right
  have stack : (workArea c.cpu).base = (workArea d.cpu).base := by rw [work_address,work_address,pub.stack]
  rw [traceT,← pub.input,← stack,← traceS] at pathT
  have small : a.length ≤ 32 := by
    rw [traceS]
    change 31 ≤ 32
    decide
  exact ⟨_,_,a,small,pathS,pathT,resultS,resultT⟩

end Crypto.BlsFp2Sqrt.X86_64
