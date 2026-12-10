import Proofs.BlsG1Uncompress.X86CallerFinishAccess
import Proofs.BlsG1Uncompress.X86NegateWrapper

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def negateReady (s : Cpu) := execute negateArgs (execute negateCopy s)
def negateEntered (fast : Bool) (s : Cpu) := step (negateSite fast) (negateReady s)

structure NegateCopyAccess (rights : Authority) (s : Cpu) : Prop where
  src : (copyRegion (s.regs.get .rsp + 48#64) 6).Valid
  dst : (copyRegion (maskedArea s) 6).Valid
  separate : (copyRegion (s.regs.get .rsp + 48#64) 6).Disjoint (copyRegion (maskedArea s) 6)
  grants : DataGrants rights negateCopy s

theorem negate_copy_access {fast : Bool} {base : Val} {rights : Authority} {o s : Cpu} {n : Nat}
    (res : CallerResources fast base rights o) (f : CallerSelectedRoot base false o s n) :
    NegateCopyAccess (callerAuthority fast base o rights) s := by
  have valid := caller_frame_valid res
  have src : copyRegion (s.regs.get .rsp + 48#64) 6 = regionSlice (callerFrame o) 1152 48 :=
    caller_stack_window f.stack 48 48
  have dst : copyRegion (maskedArea s) 6 = regionSlice (callerFrame o) 1248 48 :=
    caller_stack_window f.stack 144 48
  have vs : (copyRegion (s.regs.get .rsp + 48#64) 6).Valid := by
    rw [src]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
  have vd : (copyRegion (maskedArea s) 6).Valid := by
    rw [dst]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
  refine ⟨vs, vd, ?_, ?_⟩
  · rw [src, dst]
    exact regionSlices_disjoint _ 1152 48 1248 48 valid (by decide) (by change _ ≤ 1368; decide)
  · apply copy_region_grants (negate_copy_observations s f.live)
    · simp
    · exact checked_supported (by decide +kernel : checkFragment 0x222 negateCopy = true)
    · exact vs
    · exact vd
    · intro p held
      exact caller_frame_slice_read res 1152 48 (by decide) p (src ▸ held)
    · intro p held
      exact caller_write res p (caller_slice res 1248 48 (by decide) p (dst ▸ held))

def negateImage (fast : Bool) : CompleteImage fast := .inr (.inr (.inr ()))

theorem negate_target {fast : Bool} {base : Val} {o : Cpu} {rights : Authority}
    (res : CallerResources fast base rights o) : canonical (negateAt fast base) = true := by
  have h := ((caller_code_authority res (negateImage fast)).code 0 (by change 0 < Crypto.Keccak256.byteLength Crypto.BlsFpNeg.X86_64.Standard.ActualRules.imageInstructions; decide +kernel)).1
  change canonical (negateAt fast base + 0#64) = true at h
  rwa [BitVec.add_zero] at h

structure NegateEdge (fast : Bool) (base : Val) (s entry : Cpu) : Prop where
  pc : entry.rip = negateAt fast base
  stack : entry.regs.get .rsp = s.regs.get .rsp - 8#64
  src : entry.regs.get .rdi = s.regs.get .rsp + 144#64
  dst : entry.regs.get .rsi = s.regs.get .rsp + 48#64
  live : entry.ms = none
  output : entry.regs.get .rbp = s.regs.get .rbp
  header : entry.regs.get .r12 = s.regs.get .r12
  memory : entry.mem = (execute negateCopy s).mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x295#64)

theorem negate_edge {fast : Bool} {base : Val} {s : Cpu}
    (pc : s.rip = base + 0x222#64) (copied : NegateCopied s (execute negateCopy s))
    (target : canonical (negateAt fast base) = true) :
    (negateReady s).rip = base + 0x290#64 ∧ NegateEdge fast base s (negateEntered fast s) := by
  have args := negate_prepared _ copied.live
  have atCall : (negateReady s).rip = base + 0x290#64 := by
    unfold negateReady
    rw [args.pc, copied.pc, pc]; bv_omega
  refine ⟨atCall, ?_⟩
  unfold negateEntered
  rw [negate_call_effect fast _ atCall args.live target]
  constructor <;> simp (config := {decide := true}) only [negateReady, Regs.get_set_same, Regs.get_set_ne,
    args.stack, args.operandA, args.operandB, args.live, args.memory, args.rbp, args.r12,
    copied.stack, copied.output, copied.header] <;> rfl

theorem caller_negate_entry_paired {fast : Bool} {base : Val} {ra rb : Authority}
    {a b s t : Cpu} {n : Nat} {events}
    (left : CallerResources fast base ra a) (right : CallerResources fast base rb b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp)
    (pa : LinkedReplay (completeFamily fast base) (callerAuthority fast base a ra) a events s)
    (pb : LinkedReplay (completeFamily fast base) (callerAuthority fast base b rb) b events t)
    (fa : CallerSelectedRoot base false a s n) (fb : CallerSelectedRoot base false b t n) :
    ∃ es, LinkedReplay (completeFamily fast base) (callerAuthority fast base a ra) a es (negateEntered fast s) ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rb) b es (negateEntered fast t) ∧
      NegateCopied s (execute negateCopy s) ∧ NegateCopied t (execute negateCopy t) ∧
      NegateEdge fast base s (negateEntered fast s) ∧ NegateEdge fast base t (negateEntered fast t) ∧ es.length ≤ events.length + 100 := by
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  have ca := negate_copy_access left fa
  have cb := negate_copy_access right fb
  have same : s.regs.get .rsp = t.regs.get .rsp := by rw [fa.stack, fb.stack, stackEq]
  obtain ⟨_, xa, xb, ea, eb, copyCount⟩ := profile_negate_copy_paired fast s t fa.pc fb.pc
    (pa.keeps_code ⟨codeA.code, codeA.separate⟩ imageA) (pb.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
    codeA codeB fa.live fb.live same ca.src cb.src ca.dst cb.dst ca.separate cb.separate ca.grants cb.grants
  have pcA : (execute negateCopy s).rip = base + 0x283#64 := by rw [ea.pc, fa.pc, BitVec.add_assoc]; rfl
  have pcB : (execute negateCopy t).rip = base + 0x283#64 := by rw [eb.pc, fb.pc, BitVec.add_assoc]; rfl
  have ia := xa.keeps_code ⟨codeA.code, codeA.separate⟩ (pa.keeps_code ⟨codeA.code, codeA.separate⟩ imageA)
  have ib := xb.keeps_code ⟨codeB.code, codeB.separate⟩ (pb.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
  have grants (r : Authority) (u : Cpu) (live : u.ms = none) : DataGrants r negateArgs u := by
    simp only [negateArgs, DataGrants]
    refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  obtain ⟨_, aa⟩ := wrapper_replay_image (negate_args_checked fast) pcA ia codeA (grants _ _ ea.live)
    (negate_prepared _ ea.live).live
  obtain ⟨_, ab⟩ := wrapper_replay_image (negate_args_checked fast) pcB ib codeB (grants _ _ eb.live)
    (negate_prepared _ eb.live).live
  have trace : Crypto.BlsG1Neg.X86_64.observations negateArgs (execute negateCopy s) =
      Crypto.BlsG1Neg.X86_64.observations negateArgs (execute negateCopy t) := by
    simp [negateArgs, Crypto.BlsG1Neg.X86_64.observations, Crypto.Poly1305.X86_64.leaWord,
      Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      step, Crypto.ChaCha20.X86_64.fromReg, Cpu.stopped, ea.live, eb.live, pcA, pcB, Cpu.setReg, Cpu.setRip]
  have matchTrace := (Crypto.BlsG1Neg.X86_64.replay_observes aa).trans
    (trace.trans (Crypto.BlsG1Neg.X86_64.replay_observes ab).symm)
  obtain ⟨callA, edgeA⟩ := negate_edge (fast := fast) fa.pc ea (negate_target left)
  obtain ⟨callB, edgeB⟩ := negate_edge (fast := fast) fb.pc eb (negate_target right)
  have callGrant {o u : Cpu} {rights : Authority} (res : CallerResources fast base rights o)
      (f : CallerSelectedRoot base false o u n) (co : NegateCopied u (execute negateCopy u))
      (pc : (negateReady u).rip = base + 0x290#64) :
      PermittedAccesses (callerAuthority fast base o rights) (negateReady u) (negateSite fast) (callPush (negateReady u)) := by
    refine ⟨caller_wrapper_fetch res _ _ pc (by cases fast <;> decide +kernel), ?_⟩
    intro access member p hit
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨j, fits, rfl⟩ := hit
    have st : (negateReady u).regs.get .rsp - 8#64 = o.regs.get .rsp - 272#64 := by
      unfold negateReady
      rw [(negate_prepared _ co.live).stack, co.stack, f.stack]; bv_omega
    change canonical ((negateReady u).regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ _
    simp only [callPush, st]
    exact caller_write res _ (caller_parser_slot res j fits)
  let firstA := xa.append (profile_wrapper_linked aa)
  let firstB := xb.append (profile_wrapper_linked (matchTrace.symm ▸ ab))
  have callRunA := negate_call_replay fast (negateReady s) callA (negate_prepared _ ea.live).live
    (firstA.keeps_code ⟨codeA.code, codeA.separate⟩ (pa.keeps_code ⟨codeA.code, codeA.separate⟩ imageA))
    (callGrant left fa ea callA)
  have callRunB := negate_call_replay fast (negateReady t) callB (negate_prepared _ eb.live).live
    (firstB.keeps_code ⟨codeB.code, codeB.separate⟩ (pb.keeps_code ⟨codeB.code, codeB.separate⟩ imageB))
    (callGrant right fb eb callB)
  have callTrace : [( (negateReady s).rip, negateSite fast, callPush (negateReady s))] =
      [((negateReady t).rip, negateSite fast, callPush (negateReady t))] := by
    rw [callA, callB]
    simp only [callPush, negateReady, (negate_prepared _ ea.live).stack,
      (negate_prepared _ eb.live).stack, ea.stack, eb.stack, same]
  exact ⟨_, pa.append (wrapper_in_complete (firstA.append callRunA)),
    pb.append (wrapper_in_complete (firstB.append (callTrace.symm ▸ callRunB))), ea, eb, edgeA, edgeB, by
      simp only [List.length_append, List.length_singleton, copyCount,
        Crypto.BlsG1Neg.X86_64.replay_observes aa, wrapper_observations_length]
      have bound : negateCopy.length + negateArgs.length + 1 ≤ 100 := by decide +kernel
      omega⟩

end Crypto.BlsG1Uncompress.X86_64

