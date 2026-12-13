import Proofs.BlsFp6MulVStandard.X86Call
import Proofs.BlsFp6MulVStandard.X86Return

namespace Crypto.BlsFp6MulVStandard.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (Replay DataGrants loaded)
open Crypto.HMACSHA256.X86_64 (returnCode)

open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Neg (fullRegion fp2Region coefficients_disjoint)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_valid slice_inside)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

private theorem jump_grants (sha : Bool) (s : Cpu) (b : Boundary s) (p : Prepared s (arguments s))
    {a : Authority} (g : Grants s a) (code : CodeAuthority (wrapperBytes sha) s.rip a) :
    PermittedAccesses a (arguments s) (branch sha) (callEvent sha (arguments s)).2.2 := by
  constructor
  · rintro addr ⟨i, fit, rfl⟩
    rw [p.pc, BitVec.add_assoc, ← show BitVec.ofNat 64 31 = 31#64 from rfl, ← BitVec.ofNat_add]
    apply code.code
    rw [wrapper_size]
    change i < 5 at fit
    omega
  · intro access listed addr inside
    change access ∈ [⟨true, (arguments s).regs.get .rsp - 8#64, 8⟩] at listed
    obtain rfl := List.mem_singleton.mp listed
    obtain ⟨i, fit, rfl⟩ := inside
    rw [p.rsp, ← link_base]
    have held := caller_region_contains_offset (fp2Link s)
      (slice_valid _ 32 8 b.stackValid (by change 32+8 ≤ 192; decide) (by decide)) _ fit
    exact g.stackWrite _ (slice_inside _ 32 8 b.stackValid (by change 32+8 ≤ 192; decide) (by decide) _ held)

private theorem fit_piece {base : Val} (valid : (fullRegion base).Valid) (off : Nat) (fit : off+96 ≤ 288) :
    (copiedRegion (base + BitVec.ofNat 64 off) 12).Valid :=
  slice_valid (fullRegion base) off 96 valid fit (by decide)

private theorem read_piece {a : Authority} {base : Val} (valid : (fullRegion base).Valid) (off : Nat)
    (fit : off+96 ≤ 288) (granted : Crypto.BlsFp2MulNr.X86_64.Readable a (fullRegion base)) :
    Crypto.BlsFp2MulNr.X86_64.Readable a (copiedRegion (base + BitVec.ofNat 64 off) 12) :=
  fun addr h => granted addr (slice_inside (fullRegion base) off 96 valid fit (by decide) _ h)

private theorem write_piece {a : Authority} {base : Val} (valid : (fullRegion base).Valid) (off : Nat)
    (fit : off+96 ≤ 288) (granted : Crypto.BlsFp2MulNr.X86_64.Writable a (fullRegion base)) :
    Crypto.BlsFp2MulNr.X86_64.Writable a (copiedRegion (base + BitVec.ofNat 64 off) 12) :=
  fun addr h => granted addr (slice_inside (fullRegion base) off 96 valid fit (by decide) _ h)

private theorem phase_fragment (sha : Bool) (kind : Phase) {s curr : Cpu} {a : Authority}
    (image : loaded (wrapperBytes sha) s.rip curr)
    (code : CodeAuthority (wrapperBytes sha) s.rip a) (pc : curr.rip = s.rip + BitVec.ofNat 64 (phaseOffset kind)) (live : curr.ms = none)
    (d : (copiedRegion (kind.target curr) 12).Valid) (r : (copiedRegion (kind.source curr) 12).Valid)
    (apart : (copiedRegion (kind.target curr) 12).Disjoint (copiedRegion (kind.source curr) 12))
    (read : Crypto.BlsFp2MulNr.X86_64.Readable a (copiedRegion (kind.source curr) 12))
    (write : Crypto.BlsFp2MulNr.X86_64.Writable a (copiedRegion (kind.target curr) 12))
    {out : Cpu} (run : kind.run curr = out) (final : out.ms = none) :
    ∃ events, Replay (wrapperBytes sha) s.rip a curr (kind.setup ++ copy) events out ∧ Path sha s.rip a curr events out :=
  wrapper_fragment (phase_cert sha kind) pc image code (phase_grants kind curr a live d r apart read write) run final

structure Trace where
  entry : List Event
  child : List Event
  high : List Event
  middle : List Event
  low : List Event
  finish : List Event

def Trace.events (trace : Trace) (sha : Bool) (s : Cpu) :=
  trace.entry ++ [callEvent sha (arguments s)] ++ trace.child ++ trace.high ++ trace.middle ++ trace.low ++ trace.finish

structure Route {sha : Bool} {base : Val} (c : Call sha base) (t : Trace) : Prop where
  entry : Replay (wrapperBytes sha) c.cpu.rip (clipped c) c.cpu prepare t.entry (arguments c.cpu)
  nested : ∃ head low middle high tail,
    let inside := childCall sha c.cpu (clipped c) (limited_child c)
    Crypto.BlsFp2MulNrStandard.X86_64.Run inside head low middle high tail ∧
    t.child = Crypto.BlsFp2MulNrStandard.X86_64.events inside head low middle high tail
  child : ChildState sha c.cpu (afterChild sha c.cpu)
  arithmetic : Crypto.BlsFp2MulNrStandard.X86_64.VerifiedResult
    (childCall sha c.cpu (clipped c) (limited_child c)) (afterChild sha c.cpu)
  high : Replay (wrapperBytes sha) c.cpu.rip (clipped c) (afterChild sha c.cpu) (Phase.high.setup ++ copy) t.high (afterHigh (afterChild sha c.cpu))
  middle : Replay (wrapperBytes sha) c.cpu.rip (clipped c) (afterHigh (afterChild sha c.cpu)) (Phase.middle.setup ++ copy) t.middle (afterMiddle (afterChild sha c.cpu))
  low : Replay (wrapperBytes sha) c.cpu.rip (clipped c) (afterMiddle (afterChild sha c.cpu)) (Phase.low.setup ++ copy) t.low (afterCopy (afterChild sha c.cpu))
  finish : Replay (wrapperBytes sha) c.cpu.rip (clipped c) (afterCopy (afterChild sha c.cpu)) (returnCode 104#64 4) t.finish (complete (afterChild sha c.cpu))
  rotation : Rotation c.cpu (afterChild sha c.cpu)
  abi : ABI c.cpu (afterChild sha c.cpu)
  path : Path sha c.cpu.rip (clipped c) c.cpu (t.events sha c.cpu) (complete (afterChild sha c.cpu))

attribute [local irreducible] arguments afterChild afterHigh afterMiddle afterCopy complete

theorem run {sha : Bool} {base : Val} (call : Call sha base) : ∃ t, Route call t := by
  let s := call.cpu
  let b := call.boundary
  let a := clipped call
  have g := grants call
  have code := wrapper_authority call
  have p := prepared s b.live
  have start : s.rip = s.rip + BitVec.ofNat 64 0 := by simp
  obtain ⟨pre, prefixRun, prefixPath⟩ := wrapper_fragment (fragments sha).1 start call.loadedWrapper code
    (prepare_grants s b a g) (by rw [arguments]) p.live
  have before := prefixPath.keeps_code code call.loadedWrapper
  have callRun := call_path sha s p before call.target (jump_grants sha s b p g code)
  have atChild := callRun.keeps_code code before
  obtain ⟨h, l, m, u, tail, nested, inside, arithmetic, c⟩ := child_state sha s a (limited_child call)
  let inner := Crypto.BlsFp2MulNrStandard.X86_64.events (childCall sha s a (limited_child call)) h l m u tail
  have childPath := lift_child (Crypto.BlsFp2MulNrStandard.X86_64.clipped_subset _) inside
  have childMapped := childPath.keeps_code code atChild
  have rotated := rotation_effect sha s _ b.inputValid b.outputValid b.stackValid b.separate b.stackOutput c
  have fin := serial_abi sha s _ b c p rotated
  have sh : Phase.high.source (afterChild sha s) = input s + 96#64 := congrArg (· + 96#64) c.src
  have dh : Phase.high.target (afterChild sha s) = output s + 192#64 := congrArg (· + 192#64) c.dst
  obtain ⟨hi, high, highPath⟩ := phase_fragment sha .high childMapped code c.returns c.live
    (by rw [dh]; exact fit_piece b.outputValid 192 (by decide))
    (by rw [sh]; exact fit_piece b.inputValid 96 (by decide))
    (by rw [dh, sh]; exact coefficients_disjoint b.outputValid b.inputValid (.inr b.separate) 2 1 (by decide))
    (by rw [sh]; exact read_piece b.inputValid 96 (by decide) g.input)
    (by rw [dh]; exact write_piece b.outputValid 192 (by decide) g.result) (by rw [afterHigh]) rotated.high.live
  have midPC : (afterHigh (afterChild sha s)).rip = s.rip + BitVec.ofNat 64 (phaseOffset .middle) := by
    rw [rotated.high.pc, c.returns, resume, BitVec.add_assoc]; rfl
  have sm : Phase.middle.source (afterHigh (afterChild sha s)) = input s := by
    change (afterHigh (afterChild sha s)).regs.get .rbp + 0#64 = input s
    rw [BitVec.add_zero, rotated.high.savedSrc, c.src]
  have dm : Phase.middle.target (afterHigh (afterChild sha s)) = output s + 96#64 := congrArg (· + 96#64) (rotated.high.savedDst.trans c.dst)
  obtain ⟨mid, middle, middlePath⟩ := phase_fragment sha .middle (highPath.keeps_code code childMapped) code midPC
    rotated.high.live
    (by rw [dm]; exact fit_piece b.outputValid 96 (by decide))
    (by rw [sm]; simpa only [BitVec.add_zero] using fit_piece b.inputValid 0 (by decide))
    (by
      rw [dm, sm]
      simpa [Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset] using
        coefficients_disjoint b.outputValid b.inputValid (.inr b.separate) 1 0 (by decide))
    (by rw [sm]; simpa only [BitVec.add_zero] using read_piece b.inputValid 0 (by decide) g.input)
    (by rw [dm]; exact write_piece b.outputValid 96 (by decide) g.result)
    (by rw [afterMiddle]) rotated.middle.live
  have lowPC : (afterMiddle (afterChild sha s)).rip = s.rip + BitVec.ofNat 64 (phaseOffset .low) := by
    rw [rotated.middle.pc, midPC, BitVec.add_assoc]; rfl
  have sl : Phase.low.source (afterMiddle (afterChild sha s)) = temporary s := by
    change (afterMiddle (afterChild sha s)).regs.get .rsp + 0#64 = temporary s
    rw [BitVec.add_zero, rotated.middle.stack, rotated.high.stack, c.stack]
  have dl : Phase.low.target (afterMiddle (afterChild sha s)) = output s := by
    change (afterMiddle (afterChild sha s)).regs.get .rbx + 0#64 = output s
    rw [BitVec.add_zero, rotated.middle.savedDst, rotated.high.savedDst, c.dst]
  have wholeSource := middlePath.keeps_code code (highPath.keeps_code code childMapped)
  obtain ⟨lo, low, lowPath⟩ := phase_fragment sha .low wholeSource code lowPC rotated.middle.live
    (by rw [dl]; simpa only [BitVec.add_zero] using fit_piece b.outputValid 0 (by decide))
    (by
      rw [sl]
      change (fp2Region (temporary s)).Valid
      rw [← scratch_region]
      exact slice_valid _ 40 96 b.stackValid (by change 40+96 ≤ 192; decide) (by decide))
    (by
      rw [dl, sl]
      intro addr both
      have hit : (scratch s).Contains addr := (scratch_region s).symm ▸ both.2
      have out : (slice (fullRegion (output s)) 0 96).Contains addr := by simpa [slice, copiedRegion, fullRegion] using both.1
      exact b.stackOutput addr ⟨slice_inside _ 40 96 b.stackValid (by change 40+96 ≤ 192; decide) (by decide) _ hit,
        slice_inside _ 0 96 b.outputValid (by change 0+96 ≤ 288; decide) (by decide) _ out⟩)
    (by
      rw [sl]
      intro addr h
      have hit : (scratch s).Contains addr := (scratch_region s).symm ▸ h
      exact g.stackRead _ (slice_inside _ 40 96 b.stackValid (by change 40+96 ≤ 192; decide) (by decide) _ hit))
    (by rw [dl]; simpa only [BitVec.add_zero] using write_piece b.outputValid 0 (by decide) g.result)
    (by rw [afterCopy]) rotated.live
  obtain ⟨ending, endRun, endPath⟩ := wrapper_fragment (fragments sha).2.2 rotated.cursor (lowPath.keeps_code code wholeSource) code
    (leave_grants s b a g _ rotated) (by rw [complete]) fin.live
  refine ⟨⟨pre, inner, hi, mid, lo, ending⟩, prefixRun, ⟨h, l, m, u, tail, nested, rfl⟩, c, arithmetic, high, middle, low, endRun, rotated, fin, ?_⟩
  simpa only [Trace.events, List.append_assoc] using
    prefixPath.append (callRun.append (childPath.append (highPath.append (middlePath.append (lowPath.append endPath)))))

end Crypto.BlsFp6MulVStandard.X86_64
