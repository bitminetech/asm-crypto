import Proofs.BlsG1Decode.X86Checkpoints

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.BlsG1Uncompress.X86_64 (CallerABI callerLink callerInput callerOutput callerEncoded callerPoint
  outputCopy output_copy_observations)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.BlsFp12CyclotomicPow.X86_64 (byteView_cells)

structure Resources (adx : Bool) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  wrapper : WrapperResources adx base rights s
  output : OutputStatic rights s
  parser : ParserStatic adx base rights s
  subgroup : SubgroupStatic adx base rights s
  literals : SubgroupLiterals adx (subgroupBase base) s
  inputReadonly : ∀ p, (callerInput s).Contains p → ¬rights.writable p
  linkReadonly : ∀ p, (callerLink s).Contains p → ¬rights.writable p

structure Result (s t : Cpu) : Prop where
  abi : CallerABI s t
  preservedPlatform : platformState t = platformState s
  status : t.regs.get .rax = status (callerEncoded s)
  success : ∀ point, reference (callerEncoded s) = some point → callerPoint s t = point
  rollback : reference (callerEncoded s) = none →
    ∀ p, (callerOutput s).Contains p → t.mem.read p = s.mem.read p

structure Ready (base : Val) (ok : Bool) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (returnOffset ok)
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp - 216#64
  saved : KeptSlots s t
  output : match reference (callerEncoded s) with
    | none => ok = false ∧ ∀ p, (callerOutput s).Contains p → t.mem.read p = s.mem.read p
    | some point => ok = true ∧ callerPoint s t = point

theorem finish_caller {adx base rights s t before} (res : Resources adx base rights s)
    (path : LinkedReplay (family adx base) rights s before t) (ok : Bool) (ready : Ready base ok s t) :
    let out := execute (ReturnLane ok) t
    LinkedReplay (family adx base) rights s (before ++ observations (ReturnLane ok) t) out ∧ Result s out := by
  have link : t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    have linkValid : (callerLink s).Valid := by
      have h := res.wrapper.extent
      unfold fullStack at h
      have n : (s.regs.get .rsp - 2504#64).toNat = (s.regs.get .rsp).toNat - 2504 := by
        rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using res.wrapper.space)]
        rfl
      change (s.regs.get .rsp - 2504#64).toNat + 2512 ≤ 2^64 at h
      rw [n] at h
      change (s.regs.get .rsp).toNat + 8 ≤ 2^64
      have room := res.wrapper.space
      omega
    have word := read_word_of_frame linkValid
      (fun p h => byteView_cells (path.keeps_unwritable p (res.linkReadonly p h))) 0 (by change 0 + 8 ≤ 8; decide)
    unfold callerLink at word
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using word
  obtain ⟨suffix, abi, stat, memory⟩ :=
    retire_wrapper res.wrapper res.output path ok ready.pc ready.live ready.stack ready.saved link
  have run := path.append suffix
  refine ⟨run, ⟨abi, run.keeps_platform, ?_, ?_, ?_⟩⟩
  · rw [stat]
    unfold status
    have computed := ready.output
    cases h : reference (callerEncoded s) <;> rw [h] at computed <;> simp [computed.1]
  · intro point h
    have computed := ready.output
    rw [h] at computed
    unfold callerPoint at computed ⊢
    rw [memory]
    exact computed.2
  · intro h p hit
    have computed := ready.output
    rw [h] at computed
    rw [memory]
    exact computed.2 p hit

theorem copy_ready {adx base rights s t before} (res : Resources adx base rights s)
    (path : LinkedReplay (family adx base) rights s before t) {point : BlsG1Neg.Point}
    (ref : reference (callerEncoded s) = some point)
    (pc : t.rip = base + 73#64) (live : t.ms = none) (stack : t.regs.get .rsp = s.regs.get .rsp - 216#64)
    (dst : t.regs.get .rbp = s.regs.get .rsi) (slots : KeptSlots s t)
    (pointValue : readPoint (byteView t.mem) (pointSlot s).base = point) :
    LinkedReplay (family adx base) rights s (before ++ observations outputCopy t) (execute outputCopy t) ∧
      Ready base true s (execute outputCopy t) := by
  obtain ⟨copy, nextPC, nextLive, nextSP, result, unchanged⟩ :=
    copy_output_point res.wrapper res.output path pc live stack dst
  refine ⟨path.append copy, ⟨nextPC, nextLive, nextSP, slots.relay ?_, ?_⟩⟩
  · intro p held
    exact unchanged p (fun out => res.output.apart p
      ⟨slice_inside _ 2456 56 res.wrapper.extent (by change _ ≤ 2512; decide) (by decide) p held, out⟩)
  · rw [ref]
    exact ⟨rfl, result.trans pointValue⟩

theorem finish_public {s t : Cpu} (ok : Bool)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    observations (ReturnLane ok) s = observations (ReturnLane ok) t := by
  rw [return_events ok s ls, return_events ok t lt, pc, stack]

theorem copy_public {s t : Cpu}
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (dst : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
    observations outputCopy s = observations outputCopy t := by
  rw [output_copy_observations s ls, output_copy_observations t lt, pc, stack, dst]

end Crypto.BlsG1Decode.X86_64
