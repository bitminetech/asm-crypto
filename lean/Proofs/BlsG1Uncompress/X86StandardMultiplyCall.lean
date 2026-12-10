import Proofs.BlsG1Uncompress.X86StandardMultiply

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

inductive StandardMultiplySite where
  | square | cube
  deriving DecidableEq

def StandardMultiplySite.offset : StandardMultiplySite → Nat
  | .square => 0x1a8
  | .cube => 0x1c1

def StandardMultiplySite.call (site : StandardMultiplySite) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (Crypto.BlsG1Uncompress.x86MulDelta - site.offset - 5))), 5⟩

theorem standard_multiply_call_decode (site : StandardMultiplySite) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk Crypto.BlsG1Uncompress.x86Instructions site.offset =
      some site.call := by
  cases site <;> decide +kernel

theorem standard_multiply_call_effect {base : Val} (s : Cpu) (site : StandardMultiplySite)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (target : canonical (standardMultiplyAt base) = true) :
    step site.call s = { s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site.offset + 5))
      rip := standardMultiplyAt base } := by
  have resume : s.rip + 5#64 = base + BitVec.ofNat 64 (site.offset + 5) := by
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have dest : s.rip + 5#64 + BitVec.ofInt 64 (Crypto.BlsG1Uncompress.x86MulDelta - site.offset - 5) = standardMultiplyAt base := by
    rw [resume]
    cases site <;> simp only [StandardMultiplySite.offset, standardMultiplyAt, Crypto.BlsG1Uncompress.x86MulDelta, BitVec.add_assoc] <;> bv_omega
  unfold StandardMultiplySite.call
  rw [step_call_rel _ live (by rw [dest]; exact target), dest, resume]
  rfl

theorem standard_multiply_call_linked {base : Val} {rights : Authority} (s : Cpu) (site : StandardMultiplySite)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (image : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.x86Instructions base s)
    (live : s.ms = none)
    (grants : PermittedAccesses rights s site.call [⟨true, s.regs.get .rsp - 8#64, 8⟩]) :
    LinkedReplay (wrapperFamily base) rights s
      [(s.rip, site.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] (step site.call s) := by
  have fits : site.offset < 2 ^ 64 := by cases site <;> decide +kernel
  have fetched := Crypto.X86_64.FieldReplay.fetch_loaded image pc fits (standard_multiply_call_decode site)
  have observe : Crypto.BlsFpNeg.X86_64.localAccesses s site.call =
      some [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by cases site <;> rfl
  exact .step (family := wrapperFamily base) (r := ()) live fetched
    (.call _) observe grants (.nil _)

/-- A call edge uses caller grants; the multiplication child may use a
    restricted authority and is lifted back to those caller grants. -/
theorem paired_standard_multiply_call {base : Val} {s t : Cpu} (site : StandardMultiplySite)
    (left right : Crypto.BlsFpMul.X86_64.StandardCall.Invocation (standardMultiplyAt base))
    {outerS outerT : Authority} {scopeS scopeT : BorrowScope} {codeS codeT : Val → Prop}
    (authS : left.authority = parserAuthority outerS scopeS codeS)
    (authT : right.authority = parserAuthority outerT scopeT codeT)
    (pcS : s.rip = base + BitVec.ofNat 64 site.offset) (pcT : t.rip = base + BitVec.ofNat 64 site.offset)
    (imageS : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.x86Instructions base s)
    (imageT : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.x86Instructions base t)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (grantS : PermittedAccesses outerS s site.call [⟨true, s.regs.get .rsp - 8#64, 8⟩])
    (grantT : PermittedAccesses outerT t site.call [⟨true, t.regs.get .rsp - 8#64, 8⟩])
    (entryS : left.cpu = step site.call s) (entryT : right.cpu = step site.call t)
    (sameStack : s.regs.get .rsp = t.regs.get .rsp)
    (same : Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers left.cpu right.cpu) :
    ∃ events, LinkedReplay (standardParserFamily base) outerS s events
      (Crypto.ChaCha20.X86_64.execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode left.cpu) ∧
    LinkedReplay (standardParserFamily base) outerT t events
      (Crypto.ChaCha20.X86_64.execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode right.cpu) ∧
    ∃ ansS ansT,
      Crypto.BlsFpMul.X86_64.StandardCall.NativeResult left.cpu
        (Crypto.ChaCha20.X86_64.execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode left.cpu) ansS ∧
      Crypto.BlsFpMul.X86_64.StandardCall.NativeResult right.cpu
        (Crypto.ChaCha20.X86_64.execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode right.cpu) ansT := by
  obtain ⟨events, runS, runT, ansS, ansT, resultS, resultT, _⟩ := paired_standard_multiply left right same
  rw [authS] at runS
  rw [authT] at runT
  have firstS := standard_multiply_call_linked s site pcS imageS liveS grantS
  have firstT := standard_multiply_call_linked t site pcT imageT liveT grantT
  rw [← entryS] at firstS
  rw [← entryT] at firstT
  have equal : ([(s.rip, site.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] : List Event) =
      [(t.rip, site.call, [⟨true, t.regs.get .rsp - 8#64, 8⟩])] := by rw [pcS, pcT, sameStack]
  rw [← equal] at firstT
  exact ⟨_, (wrapper_standard_parser_family firstS).append (standard_parser_replay_outer runS),
    (wrapper_standard_parser_family firstT).append (standard_parser_replay_outer runT), ansS, ansT, resultS, resultT⟩

end Crypto.BlsG1Uncompress.X86_64
