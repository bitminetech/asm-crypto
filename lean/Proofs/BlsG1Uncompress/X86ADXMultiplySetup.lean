import Proofs.BlsG1Uncompress.X86ADXMultiplyArgs

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

def ADXMultiplySite.arg1 : ADXMultiplySite → Instr
  | .square => leaWord .rdi .rsp 0 4
  | .cube => leaWord .rdi .rsp 144 8

def ADXMultiplySite.arg2 : ADXMultiplySite → Instr := fun _ => leaWord .rsi .rsp 0 4

def ADXMultiplySite.arg3 : ADXMultiplySite → Instr
  | .square => leaWord .rdx .rsp 144 8
  | .cube => leaWord .rdx .rsp 48 8

def ADXMultiplySite.arg2Offset : ADXMultiplySite → Nat
  | .square => 0x19c
  | .cube => 0x1b5

def ADXMultiplySite.arg3Offset : ADXMultiplySite → Nat
  | .square => 0x1a0
  | .cube => 0x1b9

theorem adx_multiply_arg_decodes (site : ADXMultiplySite) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk Crypto.BlsG1Uncompress.ADX.x86Instructions site.argsOffset = some site.arg1 ∧
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk Crypto.BlsG1Uncompress.ADX.x86Instructions site.arg2Offset = some site.arg2 ∧
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk Crypto.BlsG1Uncompress.ADX.x86Instructions site.arg3Offset = some site.arg3 := by
  cases site <;> decide +kernel

theorem adx_multiply_arg_form (site : ADXMultiplySite) :
    Crypto.BlsFpNeg.X86_64.LocalForm site.arg1 ∧ Crypto.BlsFpNeg.X86_64.LocalForm site.arg2 ∧
      Crypto.BlsFpNeg.X86_64.LocalForm site.arg3 := by
  cases site <;> exact ⟨Crypto.BlsG1Neg.X86_64.wrapper_form (by decide +kernel),
    Crypto.BlsG1Neg.X86_64.wrapper_form (by decide +kernel), Crypto.BlsG1Neg.X86_64.wrapper_form (by decide +kernel)⟩

private theorem adx_arg_linked {base : Val} {rights : Authority} (s : Cpu) (i : Instr) (off : Nat)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s)
    (live : s.ms = none) (fits : off < 2 ^ 64)
    (decode : Crypto.X86_64.FieldReplay.decodeAt decodeChunk Crypto.BlsG1Uncompress.ADX.x86Instructions off = some i)
    (form : Crypto.BlsFpNeg.X86_64.LocalForm i)
    (observed : Crypto.BlsFpNeg.X86_64.localAccesses s i = some [])
    (grants : PermittedAccesses rights s i []) :
    LinkedReplay (adxWrapperFamily base) rights s [(s.rip, i, [])] (step i s) := by
  have fetched := Crypto.X86_64.FieldReplay.fetch_loaded image pc fits decode
  exact .step (family := adxWrapperFamily base) (r := ()) live fetched (.localInstruction form) observed grants (.nil _)

/-- All three argument instructions are fetched from the ADX wrapper image. -/
theorem adx_multiply_args_replay {base : Val} {rights : Authority} (s : Cpu) (site : ADXMultiplySite)
    (pc : s.rip = base + BitVec.ofNat 64 site.argsOffset)
    (image : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s)
    (live : s.ms = none)
    (first : PermittedAccesses rights s site.arg1 [])
    (second : PermittedAccesses rights (step site.arg1 s) site.arg2 [])
    (third : PermittedAccesses rights (step site.arg2 (step site.arg1 s)) site.arg3 []) :
    LinkedReplay (adxWrapperFamily base) rights s
      [(s.rip, site.arg1, []), (s.rip + BitVec.ofNat 64 site.arg1.len, site.arg2, []),
       (s.rip + BitVec.ofNat 64 (site.arg1.len + site.arg2.len), site.arg3, [])]
      (execute site.args s) := by
  cases site with
  | square =>
    simp only [ADXMultiplySite.arg1, ADXMultiplySite.arg2, ADXMultiplySite.arg3,
      ADXMultiplySite.argsOffset, ADXMultiplySite.arg2Offset, ADXMultiplySite.arg3Offset,
      ADXMultiplySite.args, standardSquareArgs] at *
    simp only [execute, List.foldl_cons, List.foldl_nil]
    have h1 := lea_word_effect s .rdi .rsp 0 4 live
    have l1 : (step (leaWord .rdi .rsp 0 4) s).ms = none := by rw [h1]; exact live
    have h2 := lea_word_effect (step (leaWord .rdi .rsp 0 4) s) .rsi .rsp 0 4 l1
    have p1 : (step (leaWord .rdi .rsp 0 4) s).rip = base + 0x19c#64 := by rw [h1, pc, BitVec.add_assoc]; rfl
    have p2 : (step (leaWord .rsi .rsp 0 4) (step (leaWord .rdi .rsp 0 4) s)).rip = base + 0x1a0#64 := by rw [h2, p1, BitVec.add_assoc]; rfl
    have l2 : (step (leaWord .rsi .rsp 0 4) (step (leaWord .rdi .rsp 0 4) s)).ms = none := by rw [h2]; exact l1
    have im1 : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base (step (leaWord .rdi .rsp 0 4) s) := by simpa only [Crypto.X86_64.FieldReplay.loaded, h1] using image
    have im2 : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base (step (leaWord .rsi .rsp 0 4) (step (leaWord .rdi .rsp 0 4) s)) := by simpa only [Crypto.X86_64.FieldReplay.loaded, h2] using im1
    have dec := adx_multiply_arg_decodes .square
    have form := adx_multiply_arg_form .square
    have x := adx_arg_linked s _ 0x198 pc image live (by decide) dec.1 form.1 rfl first
    have y := adx_arg_linked _ _ 0x19c p1 im1 l1 (by decide) dec.2.1 form.2.1 rfl second
    have z := adx_arg_linked _ _ 0x1a0 p2 im2 l2 (by decide) dec.2.2 form.2.2 rfl third
    have r1 : (step (leaWord .rdi .rsp 0 4) s).rip = s.rip + 4#64 := by rw [h1]
    have r2 : (step (leaWord .rsi .rsp 0 4) (step (leaWord .rdi .rsp 0 4) s)).rip = s.rip + 8#64 := by rw [h2, h1, BitVec.add_assoc]; rfl
    have run := (x.append y).append z
    simp only [List.singleton_append, List.cons_append, List.nil_append, r1, r2] at run
    simpa [ADXMultiplySite.arg1, ADXMultiplySite.arg2, ADXMultiplySite.arg3, leaWord] using run
  | cube =>
    simp only [ADXMultiplySite.arg1, ADXMultiplySite.arg2, ADXMultiplySite.arg3,
      ADXMultiplySite.argsOffset, ADXMultiplySite.arg2Offset, ADXMultiplySite.arg3Offset,
      ADXMultiplySite.args, standardCubeArgs] at *
    simp only [execute, List.foldl_cons, List.foldl_nil]
    have h1 := lea_word_effect s .rdi .rsp 144 8 live
    have l1 : (step (leaWord .rdi .rsp 144 8) s).ms = none := by rw [h1]; exact live
    have h2 := lea_word_effect (step (leaWord .rdi .rsp 144 8) s) .rsi .rsp 0 4 l1
    have p1 : (step (leaWord .rdi .rsp 144 8) s).rip = base + 0x1b5#64 := by rw [h1, pc, BitVec.add_assoc]; rfl
    have p2 : (step (leaWord .rsi .rsp 0 4) (step (leaWord .rdi .rsp 144 8) s)).rip = base + 0x1b9#64 := by rw [h2, p1, BitVec.add_assoc]; rfl
    have l2 : (step (leaWord .rsi .rsp 0 4) (step (leaWord .rdi .rsp 144 8) s)).ms = none := by rw [h2]; exact l1
    have im1 : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base (step (leaWord .rdi .rsp 144 8) s) := by simpa only [Crypto.X86_64.FieldReplay.loaded, h1] using image
    have im2 : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base (step (leaWord .rsi .rsp 0 4) (step (leaWord .rdi .rsp 144 8) s)) := by simpa only [Crypto.X86_64.FieldReplay.loaded, h2] using im1
    have dec := adx_multiply_arg_decodes .cube
    have form := adx_multiply_arg_form .cube
    have x := adx_arg_linked s _ 0x1ad pc image live (by decide) dec.1 form.1 rfl first
    have y := adx_arg_linked _ _ 0x1b5 p1 im1 l1 (by decide) dec.2.1 form.2.1 rfl second
    have z := adx_arg_linked _ _ 0x1b9 p2 im2 l2 (by decide) dec.2.2 form.2.2 rfl third
    have r1 : (step (leaWord .rdi .rsp 144 8) s).rip = s.rip + 8#64 := by rw [h1]
    have r2 : (step (leaWord .rsi .rsp 0 4) (step (leaWord .rdi .rsp 144 8) s)).rip = s.rip + 12#64 := by rw [h2, h1, BitVec.add_assoc]; rfl
    have run := (x.append y).append z
    simp only [List.singleton_append, List.cons_append, List.nil_append, r1, r2] at run
    simpa [ADXMultiplySite.arg1, ADXMultiplySite.arg2, ADXMultiplySite.arg3, leaWord] using run

end Crypto.BlsG1Uncompress.X86_64
