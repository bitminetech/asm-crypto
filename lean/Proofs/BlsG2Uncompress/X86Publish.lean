import Proofs.BlsG2Uncompress.X86ZPair

set_option maxRecDepth 25000
set_option maxHeartbeats 950000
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

theorem broaden {ι : Type} {family : Family ι} (held : Subset ra wa)
    (path : LinkedReplay family ra s ev t) : LinkedReplay family wa s ev t := by
  induction path with
  | nil => exact .nil _
  | step live site form seen access _ ih =>
    exact .step live site form seen (permits_weaken held access) ih

structure CopyRoom (fast : Bool) (base : Val) (ra wa : Authority) (a : Cpu) : Prop where
  sub : Subset ra wa
  code : CodeAuthority (instructions fast) base wa
  source : (pointRegion (a.regs.get .rsp)).Valid
  dest : (pointRegion (a.regs.get .rbp)).Valid
  apart : (pointRegion (a.regs.get .rsp)).Disjoint (pointRegion (a.regs.get .rbp))
  read : ∀ p, (pointRegion (a.regs.get .rsp)).Contains p → X86.canonical p = true ∧ wa.readable p
  write : ∀ p, (pointRegion (a.regs.get .rbp)).Contains p → X86.canonical p = true ∧ wa.writable p
  slot : (Region.mk (a.regs.get .rsp + 384#64) 8).Valid
  sep : (Region.mk (a.regs.get .rsp + 384#64) 8).Disjoint (pointRegion (a.regs.get .rbp))

structure CanCopy (wa : Authority) (s : Cpu) : Prop where
  source : (copyRegion (s.regs.get .rsp) 36).Valid
  dest : (copyRegion (s.regs.get .rbp) 36).Valid
  apart : (copyRegion (s.regs.get .rsp) 36).Disjoint (copyRegion (s.regs.get .rbp) 36)
  grants : DataGrants wa outputCopy s

theorem CopyRoom.access (room : CopyRoom fast base ra wa a) (h : AtOffset base 0x38a a s) :
    CanCopy wa s := by
  refine ⟨by rw [h.stack]; exact room.source, by rw [h.output]; exact room.dest,
    by rw [h.stack, h.output]; exact room.apart, ?_⟩
  have seen := output_copy_observations s h.live
  rw [h.stack, h.output] at seen
  apply copy_region_grants seen _ (checked_supported (output_checked fast))
    room.source room.dest room.read room.write
  intro e hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl <;> rfl

structure Published (fast : Bool) (base : Val) (wa : Authority) (a : Cpu) (ev : List Event)
    (t : Cpu) (x z : Element) : Prop where
  path : LinkedReplay (signedFamily fast base) wa a ev t
  next : Reached fast base 0x58a wa a t
  point : readPoint (byteView t.mem) (a.regs.get .rbp) = ⟨x, z, one⟩
  sign : t.mem.readSize .q (a.regs.get .rsp + 384#64) = signValue z
  second : coord a t 96 = z

theorem Projective.source (p : Projective fast base ra a ev s x z) (c : CopyRoom fast base ra wa a)
    (second : coord a s 96 = z) : coord a (execute outputCopy s) 96 = z := by
  have h := p.next.cursor
  have access := c.access h
  apply Eq.trans _ second
  unfold coord
  apply congrArg Crypto.BlsFp2Add.Coefficients.bytes
  apply Crypto.BlsFp6Neg.fp2_bytes_agree _ _
    (slice_valid _ 96 96 c.source (by change 96 + 96 ≤ 288; decide) (by decide))
  intro addr hit
  apply output_outside s h.live access.source access.dest access.apart
  rw [h.output]
  intro written
  exact c.apart addr ⟨slice_inside _ 96 96 c.source (by change 96 + 96 ≤ 288; decide)
    (by decide) addr hit, written⟩

theorem Projective.publish (p : Projective fast base ra a ev s x z) (room : CopyRoom fast base ra wa a)
    (path : LinkedReplay (profileWrapperFamily fast base) wa s trail (execute outputCopy s))
    (facts : OutputCopied s (execute outputCopy s)) :
    Published fast base wa a (ev ++ trail) (execute outputCopy s) x z := by
  have h := p.next.cursor
  have access := room.access h
  have point := p.point
  simp only [readPoint, BlsG2Neg.Point.mk.injEq] at point
  have second : coord a s 96 = z := point.2.1
  have full := (broaden room.sub p.path).append ((wrapper_root path).sumLeft _)
  refine ⟨full, ⟨⟨?_, facts.live, facts.stack.trans h.stack, facts.input.trans h.input,
    facts.output.trans h.output, facts.header.trans h.header⟩, preserved full,
    path.keeps_code ⟨room.code.code, room.code.separate⟩ p.next.image⟩, ?_, ?_, p.source room second⟩
  · rw [facts.pc, h.pc, BitVec.add_assoc]; rfl
  · rw [facts.memory, h.output, h.stack, copy_point_value]; exact p.point
  · apply Eq.trans _ p.sign
    apply outside_word _ _ _ room.slot
    intro addr hit
    apply output_outside s h.live access.source access.dest access.apart
    rw [h.output]
    exact fun written => room.sep addr ⟨hit, written⟩

theorem publish_paired (pair : HeaderPair fast base ra rb a b)
    (p : Projective fast base ra a ev s x z) (q : Projective fast base rb b ev t x z)
    (l : CopyRoom fast base ra wa a) (r : CopyRoom fast base rb wb b) :
    ∃ e u v, e.length = ev.length + 146 ∧ Published fast base wa a e u x z ∧ Published fast base wb b e v x z := by
  have c := pair.cursor_at p.next q.next
  have f := l.access p.next.cursor
  have g := r.access q.next.cursor
  obtain ⟨trail, first, second, left, right, count⟩ := profile_output_copy_paired fast s t c.pcA c.pcB
    c.imageA c.imageB l.code r.code c.liveA c.liveB c.stack c.output f.source g.source f.dest g.dest
    f.apart g.apart f.grants g.grants
  refine ⟨_, _, _, ?_, p.publish l first left, q.publish r second right⟩
  rw [List.length_append, count]
  rfl

#print axioms broaden
#print axioms CopyRoom.access
#print axioms Projective.source
#print axioms Projective.publish
#print axioms publish_paired

end Crypto.BlsG2Uncompress.X86_64
