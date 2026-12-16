import Proofs.KzgFft.X86Calls

namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)


def prepared (adx : Bool) (k : Field) (s : Cpu) := execute (arguments adx k) s

def callEvents (adx : Bool) (k : Field) (s : Cpu) : List Event :=
  parentTrace (arguments adx k) s ++ [((prepared adx k s).rip,callAt (site k) (delta adx k),
    [⟨true,(prepared adx k s).regs.get .rsp - 8#64,8⟩])]

private theorem args_ok (adx : Bool) (k : Field) : checkFragment adx (startPC k) (arguments adx k) = true := by
  cases k with
  | mul => exact (fragments adx).productArgsOK
  | sub => exact (fragments adx).diffArgsOK
  | add => exact (fragments adx).sumArgsOK
  | double => exact (fragments adx).doubleArgsOK
  | scale => exact (fragments adx).scaleArgsOK

private theorem jump_ok (adx : Bool) (k : Field) : decodeAt adx (site k) =
    some (callAt (site k) (delta adx k)) := by
  cases k with
  | mul => exact (fragments adx).productCallOK
  | sub => exact (fragments adx).diffCallOK
  | add => exact (fragments adx).sumCallOK
  | double => exact (fragments adx).doubleCallOK
  | scale => exact (fragments adx).scaleCallOK

variable {c d : Context} {s t : Cpu} {k : Field} {i : Nat}


theorem local_read (h : Ready c s) (sp : s.regs.get .rsp = c.frame.low)
    (off : Nat) (fit : off + 8 ≤ 88) :
    ∀ p, DataByte ⟨false,s.regs.get .rsp + BitVec.ofNat 64 off,8⟩ p →
      canonical p = true ∧ c.auth.readable p := by
  rw [sp]
  rintro _ ⟨j,hj,rfl⟩
  have fits : c.frame.child+off+8 ≤ c.frame.bytes := by change 72+off+8 ≤ 208;omega
  have ok := h.layout.good.extent _ _ fits
  apply h.read _ ∘ Or.inr
  apply h.layout.good.inside _ _ fits
  rw [Stack.base] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok j hj

theorem arg_grants (h : Ready c s) (live : s.ms = none) (sp : s.regs.get .rsp = c.frame.low) (k : Field) :
    DataGrants c.auth (arguments c.adx k) s := by
  cases k with
  | mul => rw [arguments,productArgs_bytes]; exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨false,s.regs.get .rsp + 48#64,8⟩],by simp (config := {decide := true}) (disch := first | rfl | decide | exact live) [step_lea,step_mov_reg_mem,step_shift_reg_nonzero,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes],by simpa using local_read h sp 48 (by decide)⟩,trivial⟩
  | sub => rw [arguments,diffArgs_bytes]; exact ⟨⟨[⟨false,s.regs.get .rsp + 40#64,8⟩],by simp (config := {decide := true}) (disch := first | rfl | decide | exact live) [step_lea,step_mov_reg_mem,step_shift_reg_nonzero,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes],by simpa using local_read h sp 40 (by decide)⟩,⟨[],rfl,by simp⟩,⟨[⟨false,s.regs.get .rsp + 48#64,8⟩],by simp (config := {decide := true}) (disch := first | rfl | decide | exact live) [step_lea,step_mov_reg_mem,step_shift_reg_nonzero,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes],by simpa using local_read h sp 48 (by decide)⟩,trivial⟩
  | add => rw [arguments,sumArgs_bytes]; exact ⟨⟨[⟨false,s.regs.get .rsp + 40#64,8⟩],by simp (config := {decide := true}) (disch := first | rfl | decide | exact live) [step_lea,step_mov_reg_mem,step_shift_reg_nonzero,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes],by simpa using local_read h sp 40 (by decide)⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  | double => rw [arguments,doubleArgs_bytes]; exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  | scale => rw [arguments,scaleArgs_bytes]; exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem call_path (h : Ready c s) (start : s.rip = c.base + BitVec.ofNat 64 (startPC k))
    (alive : s.ms = none) (sp : s.regs.get .rsp = c.frame.low)
    (target : canonical (receiver c.adx c.base k) = true) :
    c.Path s (callEvents c.adx k s) (entered c.adx c.base k (prepared c.adx k s)) := by
  have args := prepare_effect c.adx k s alive
  have pc := args.positioned start
  have live := args.2.2.2.2.2.2.1
  have path : Crypto.X86_64.Linked.LinkedReplay (mainFamily c.adx c.base) c.auth s
      (parentTrace (arguments c.adx k) s) (prepared c.adx k s) :=
    fragment_replay (args_ok c.adx k) start h.code h.rights (arg_grants h alive sp k) live
  have q := h.rights
  rw [receiver_delta] at target
  refine Walk.main (path.append (child_call_replay (prepared c.adx k s) (site k) (delta c.adx k)
    pc live target (path.keeps_code ⟨q.code,q.separate⟩ h.code) q (jump_ok c.adx k)
    ?_ (by cases k <;> decide) ?_))
  · cases c.adx <;> cases k <;> decide +kernel
  · unfold prepared
    rw [args.2.2.2.2.1,sp]
    rintro _ ⟨j,hj,rfl⟩
    have a := BatchInverse.Scratch.link h.layout.good (by change 8 ≤ 72; decide)
    exact h.write _ (.inl (a.area h.layout.good _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ a.valid j hj)))

end Crypto.Kzg.Fft.X86_64
