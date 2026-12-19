import Proofs.BlsPairingCheck.X86Restore

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsMillerLoop.X86_64 (spill Restored)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.BlsClearCofactor.X86_64 (ReturnReady)
open Crypto.BlsMillerLoop.X86_64 (RestoreReads)
open Crypto.X86_64 (savedReg)
open Crypto.BlsMillerLoop.X86_64 (Pushed push_effect pushed)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.X86_64 (callerEnter loadWord)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside)
open Crypto.X86_64 (byteView)

structure Begin (s : X86.Cpu) (auth : Authority) : Prop where
  access : BlsPairingCheck.Access (buffers s) (stack s).full (CanRead auth) (CanWrite auth)
  placed : Placed s s auth
  fits : (stack s).fits
  stackAligned : (stack s).child.toNat % 16 = 8
  code : CodeFixed (buffers s) s
  live : s.ms = none
  targets : ∀ site : Site, canonical (s.rip + BitVec.ofInt 64 site.delta) = true
  links : ∀ site : Site, canonical (site.linkValue s.rip) = true
  exitData : ExitData s auth

omit [FeatureProfile] in
theorem spill_keeps (s : X86.Cpu) (fit : (stack s).fits) :
    Keeps (buffers s) (stack s).full (memory s) (Crypto.X86_64.byteView (spill s)) := by
  intro p no
  have away : ¬(stack s).localFrame.Contains p := fun hit => no (.inr (Stack.local_in fit p hit))
  have own : (stack s).link ≤ (stack s).own := by exact (by decide : 8 ≤ 56)
  have noSave : ¬(stack s).savedArea.Contains p := fun hit => away (Stack.save_in fit own p hit)
  have far : 48 ≤ (p - savedBase s).toNat :=
    caller_outside_delta _ (Stack.save_valid fit own) p noSave
  have same : (spill s).read p = s.mem.read p := by
    rw [spill,← frame_saved_memory .entry]
    exact frame_saved_outside .entry s p far
  simp only [memory,BlsMillerLoop.X86_64.memory,byteView,Arm64.Memory.ofFn,same]

omit [FeatureProfile] in
theorem Pushed.keep (p : BlsMillerLoop.X86_64.Pushed s t) (fit : (stack s).fits) :
    Keeps (buffers s) (stack s).full (memory s) (memory t) := by
  unfold memory BlsMillerLoop.X86_64.memory
  rw [p.mem]
  exact spill_keeps s fit

omit [FeatureProfile] in
theorem pushed_args (p : Pushed s t) :
    t.regs.get .rdi = (buffers s).pairs ∧ t.regs.get .rsi = (buffers s).work ∧
    t.regs.get .rdx = (buffers s).valid := by
  exact ⟨congrArg BlsMillerLoop.Buffers.f p.args,congrArg BlsMillerLoop.Buffers.pairs p.args,
    BitVec.eq_of_toNat_eq (congrArg BlsMillerLoop.Buffers.count p.args)⟩

omit [FeatureProfile] in
theorem pushed_count (p : Pushed s t) (fit : (stack s).fits)
    (v : Frame (buffers s) (stack s).full) :
    (memory t).read64 (buffers s).pairs = BitVec.ofNat 64 (buffers s).count := by
  have eq := (Pushed.keep p fit).input v
  have shape : (memory s).read64 (buffers s).pairs = BitVec.ofNat 64 (buffers s).count := by
    simp [buffers]
  refine Eq.trans ?_ shape
  apply read64_eq_of_cells
  intro j
  exact eq _ ((buffers s).header_in _ (caller_region_contains_offset _ v.header j.val j.isLt))

theorem Begin.push (e : Begin s auth) : Pushed s (pushed s) :=
  push_effect s e.live

#print axioms spill_keeps
#print axioms Pushed.keep
#print axioms pushed_args
#print axioms pushed_count
#print axioms Begin.push

end Crypto.BlsPairingCheck.X86_64
