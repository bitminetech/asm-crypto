import Proofs.BlsG2Uncompress.X86CallerScope

set_option maxRecDepth 25000
set_option maxHeartbeats 930000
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

structure CallerPublic (a b : Cpu) : Prop where
  stack : a.regs.get .rsp = b.regs.get .rsp
  input : a.regs.get .rdi = b.regs.get .rdi
  output : a.regs.get .rsi = b.regs.get .rsi
  bytes : callerEncoded a = callerEncoded b

def callerPoint (s out : Cpu) := readPoint (byteView out.mem) (s.regs.get .rsi)

structure CallerResult (s out : Cpu) : Prop where
  abi : CallerABI s out
  value : match reference (callerEncoded s) with
    | none => out.regs.get .rax = 10#64 ∧ ∀ p, (callerOutput s).Contains p → out.mem.read p = s.mem.read p
    | some point => out.regs.get .rax = 0#64 ∧ callerPoint s out = point

def instructionBound (fast : Bool) := 10 + bodyLimit fast

structure Serial (fast : Bool) (base : Val) (ca : Authority) (s : Cpu) (ev : List Event) (out : Cpu) : Prop where
  run : LinkedReplay (completedFamily fast base) (callerAuthority fast base s ca) s ev out
  result : CallerResult s out

theorem Started.finish_body (h : Started fast base a s) (c : CallerResources fast base ca a)
    (path : LinkedReplay (completedFamily fast base)
      (bodyAuthority a true (callerAuthority fast base a ca)) s ev t)
    (result : BodyResult s t) : CallerResult a t := by
  have room := (c.placement s (h.view c)).ordinary.accept
  have saved : s.regs.get .rsp + 408#64 = savedBase a := by rw [h.stack]; unfold savedBase; bv_omega
  have keep (i : Nat) (le : i ≤ 6) :
      t.mem.readSize .q (savedBase a + BitVec.ofNat 64 (8 * i)) =
      s.mem.readSize .q (savedBase a + BitVec.ofNat 64 (8 * i)) := by
    rw [← saved]
    exact room.word (preserved path) i le
  rcases result with ok | ⟨bad, same⟩
  · refine ⟨h.abi c.start.live ok.restored ok.stack ok.live keep, ?_⟩
    rw [← h.data, ok.result, h.output]
    exact ⟨ok.status, rfl⟩
  · refine ⟨h.abi c.start.live bad.restored bad.stack bad.live keep, ?_⟩
    rw [← h.data, bad.referenceFailed]
    refine ⟨bad.status, ?_⟩
    intro p inside
    exact (same p (by rw [h.output]; exact inside)).trans (h.outside c p (fun hit => c.stackOutput p ⟨hit,inside⟩))

theorem Started.serial (h : Started fast base a s) (c : CallerResources fast base ca a)
    (capture : LinkedReplay (profileWrapperFamily fast base) (callerAuthority fast base a ca) a args s)
    (path : LinkedReplay (completedFamily fast base)
      (bodyAuthority a true (callerAuthority fast base a ca)) s ev t)
    (result : BodyResult s t) : Serial fast base ca a (args ++ ev) t :=
  ⟨(wrapper_completed capture).append (broaden (body_subset _ _ _) path), h.finish_body c path result⟩

theorem serial_paired (l : CallerResources fast base ca a) (r : CallerResources fast base cb b)
    (same : CallerPublic a b) :
    ∃ e u v, e.length ≤ instructionBound fast ∧ Serial fast base ca a e u ∧ Serial fast base cb b e v := by
  obtain ⟨_, pa, pb, n, ha, hb, pair⟩ := paired_start l.start r.start same.input same.output same.stack same.bytes
    l.invalid l.finite
  have left := l.placement _ (ha.view l)
  have right := r.placement _ (hb.view r)
  obtain ⟨_, _, _, first, second, m, one, two⟩ := body_paired pair left right ha hb l.start.live r.start.live
    (ha.input.trans (same.input.trans hb.input.symm))
  exact ⟨_, _, _, by rw [List.length_append, n]; exact Nat.add_le_add_left m 10,
    ha.serial l pa first one, hb.serial r pb second two⟩

#print axioms Started.finish_body
#print axioms Started.serial
#print axioms serial_paired

end Crypto.BlsG2Uncompress.X86_64
