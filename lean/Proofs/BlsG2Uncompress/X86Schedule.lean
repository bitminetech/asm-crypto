import Proofs.BlsG2Uncompress.X86Serial

set_option maxRecDepth 25000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

open Crypto.X86_64 (DataByte)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open EthLib.Base.ByteOrder (toLE)
variable {z : Element}

open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Uncompress.X86_64 (copy_region_grants wrapper_replay_image)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
variable {wa wb : Authority}

variable {hi lo : FieldElement}

open Crypto.HMACSHA256.X86_64 (savedBase)
variable {ca cb : Authority}

open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG1Uncompress.X86_64 (schedule_on_caller)

theorem caller_point_agree (s t : Cpu) (mem : Mem) (valid : (callerOutput s).Valid)
    (kept : ∀ p, (callerOutput s).Contains p → mem.read p = t.mem.read p) :
    callerPoint s {t with mem := mem} = callerPoint s t := by
  have lane (idx : Nat) (fits : idx + 96 ≤ 288) :
      readFp2 (byteView mem) (s.regs.get .rsi + BitVec.ofNat 64 idx) =
        readFp2 (byteView t.mem) (s.regs.get .rsi + BitVec.ofNat 64 idx) := by
    apply Crypto.BlsFp6Neg.fp2_bytes_agree _ _ (slice_valid _ idx 96 valid fits (by decide))
    intro addr hit
    simp only [byteView, Arm64.Memory.ofFn, kept addr (slice_inside _ idx 96 valid fits (by decide) addr hit)]
  have first := lane 0 (by decide)
  simp only [BitVec.add_zero] at first
  unfold callerPoint readPoint
  rw [first, lane 96 (by decide), lane 192 (by decide)]

theorem CallerResult.transport (h : CallerResult s t) (mem : Mem) (valid : (callerOutput s).Valid)
    (kept : ∀ p, (callerOutput s).Contains p → mem.read p = t.mem.read p) :
    CallerResult s {t with mem := mem} := by
  refine ⟨⟨h.abi.stack, h.abi.returnPC, h.abi.saved, h.abi.live⟩, ?_⟩
  have result := h.value
  cases ref : reference (callerEncoded s) with
  | none =>
    rw [ref] at result
    exact ⟨result.1, fun p hit => (kept p hit).trans (result.2 p hit)⟩
  | some point =>
    rw [ref] at result
    exact ⟨result.1, (caller_point_agree s t mem valid kept).trans result.2⟩

structure ScheduledCall (fast : Bool) (base : Val) (rights : Authority) (s : Cpu)
    (env : Environment (callerScope fast base s)) (events : List Event) (t : Cpu) : Prop where
  run : LinkedSchedule (completedFamily fast base) rights env 0 s events t
  result : CallerResult s t
  readonly : ∀ p, (callerScope fast base s).shared p → t.mem.read p = s.mem.read p
  platform : platformState t = platformState s
  access : ∀ e ∈ events, Crypto.Baseline.CallAccess (callerScope fast base s) (ReportedAccess e.1 e.2.1 e.2.2)

theorem Serial.schedule (path : Serial fast base ca s ev t) (c : CallerResources fast base ca s)
    (env : Environment (callerScope fast base s)) : ∃ out, ScheduledCall fast base ca s env ev out := by
  have code (p : Val) (seen : linkedCode fast base p) : (callerScope fast base s).protected p :=
    .inl (.inr (.inr (.inl seen)))
  have images (i : CompletedImage fast) (offset : Nat) (fits : offset < byteLength ((completedFamily fast base).bytes i)) :
      (callerScope fast base s).protected ((completedFamily fast base).address i + BitVec.ofNat 64 offset) :=
    code _ (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) offset fits⟩)
  obtain ⟨out, walk, kept, access⟩ := schedule_on_caller path.run env code images
  refine ⟨_, walk, path.result.transport out c.outputValid (fun p hit => kept p (.inr (.inr hit))),
    ?_, path.run.keeps_platform, access⟩
  intro p shared
  exact (kept p (.inl shared)).trans (path.run.keeps_unwritable p (fun write => c.separate p write.2 shared))

theorem caller_all_bounded (l : CallerResources fast base ca a) (r : CallerResources fast base cb b)
    (same : CallerPublic a b) (envA : Environment (callerScope fast base a)) (envB : Environment (callerScope fast base b)) :
    ∃ e u v, ScheduledCall fast base ca a envA e u ∧ ScheduledCall fast base cb b envB e v ∧
      e.length ≤ instructionBound fast := by
  obtain ⟨e, _, _, len, first, second⟩ := serial_paired l r same
  obtain ⟨u, one⟩ := first.schedule l envA
  obtain ⟨v, two⟩ := second.schedule r envB
  exact ⟨e, u, v, one, two, len⟩

#print axioms caller_point_agree
#print axioms CallerResult.transport
#print axioms Serial.schedule
#print axioms caller_all_bounded

end Crypto.BlsG2Uncompress.X86_64
