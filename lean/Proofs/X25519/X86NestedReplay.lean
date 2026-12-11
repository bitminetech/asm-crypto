import Proofs.X25519.X86CallReplay
import Proofs.X25519.X86LeafTransfer
import Proofs.X25519.X86Round

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Ladder.ARM64 (workSite workAt)

structure ImageScope (base : Val) (scope : BorrowScope) : Prop where
  main : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j)
  leaf : ∀ work : Work, ∀ j < byteLength (WorkImage work),
    scope.protected (workAddress base work + BitVec.ofNat 64 j)
  swap : ∀ j < byteLength Crypto.X25519Cswap.X86_64.instructions,
    scope.protected (swapAddress base + BitVec.ofNat 64 j)
  inverse : ∀ j < byteLength Crypto.X25519.Invert.X86_64.instructions,
    scope.protected (inverseBase base + BitVec.ofNat 64 j)

theorem work_valid_target {base : Val} {a : Authority} {s : Cpu} {i : Fin 24} {job : Work}
    (ready : WorkReady base a s) (plan : argumentsAt i = workArguments job) :
    canonical (calleeAddress base i) = true := by
  have target : calleeAddress base i = workAddress base job := by rw [calleeAddress, workAddress, plan]
  rw [target]
  have size : 0 < byteLength (WorkImage job) := by
    cases job
    · change 0 < byteLength Crypto.Ed25519.Add.X86_64.instructions; decide +kernel
    · change 0 < byteLength Crypto.Ed25519.Sub.X86_64.instructions; decide +kernel
    · change 0 < byteLength Crypto.X25519.Mul.Standard.X86_64.instructions; decide +kernel
    · change 0 < byteLength Crypto.X25519.MulA24.X86_64.instructions; decide +kernel
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (ready.images.bodyRights job |>.code 0 size).1

theorem WorkCalls.native {base : Val} {scope : BorrowScope} {a : Authority} {s out : Cpu} {index n : Nat}
    (run : WorkCalls base a index n s out) (pc : s.rip = base + BitVec.ofNat 64 (fieldPC index))
    (ready : WorkReady base a s) (held : ImageScope base scope) :
    ∃ events, NativeReplay base scope a s events out := by
  induction run with
  | nil => exact ⟨[], .nil _⟩
  | @cons idx count first middle endState inside call rest ih =>
    let site := workSite ⟨idx, inside⟩
    let job := workAt ⟨idx, inside⟩
    have geometry := work_location ⟨idx, inside⟩
    have starts : first.rip = base + BitVec.ofNat 64 (prepareOffset site) := by
      rw [fieldPC, dif_pos inside] at pc
      exact pc
    have prep := native_call site starts ready held.main (work_valid_target ready geometry.1)
    obtain ⟨body, executed⟩ := call.native
    have next : middle.rip = base + BitVec.ofNat 64 (fieldPC (idx + 1)) := by
      rw [call.effect.pc, BitVec.add_assoc, ← BitVec.ofNat_add, geometry.2]
    obtain ⟨tail, later⟩ := ih next (call.effect.ready ready)
    exact ⟨_, prep.append ((of_work executed (held.leaf job)).append later)⟩

theorem valid_swap_target {base : Val} {a : Authority} {s : Cpu} {i : Fin 24} {left right : Slot}
    (plan : argumentsAt i = ⟨.cswap, [left, right], true⟩) (ready : WorkReady base a s) :
    canonical (calleeAddress base i) = true := by
  have target : calleeAddress base i = swapAddress base := by rw [calleeAddress, plan]; rfl
  rw [target]
  have existsByte : 0 < byteLength Crypto.X25519Cswap.X86_64.instructions := by decide +kernel
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    (ready.images.swapRights.code 0 existsByte).1

theorem SwapPair.native {base : Val} {scope : BorrowScope} {a : Authority} {s out : Cpu}
    {i j : Fin 24} {swap : Bool} (run : SwapPair base a i j swap s out)
    (planX : argumentsAt i = ⟨.cswap, [.x2, .x3], true⟩)
    (planZ : argumentsAt j = ⟨.cswap, [.z2, .z3], true⟩)
    (adjacent : callOffset i + 5 = prepareOffset j)
    (pc : s.rip = base + BitVec.ofNat 64 (prepareOffset i))
    (ready : WorkReady base a s) (held : ImageScope base scope) :
    ∃ events, NativeReplay base scope a s events out := by
  obtain ⟨middle, first, _, ⟨_, firstBody⟩, _, secondBody⟩ := run.calls
  have firstCall := native_call i pc ready held.main (valid_swap_target planX ready)
  have middleReady := first.ready ready
  have position : middle.rip = base + BitVec.ofNat 64 (prepareOffset j) := by
    rw [first.pc, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]
  have secondCall := native_call j position middleReady held.main (valid_swap_target planZ middleReady)
  exact ⟨_, firstCall.append ((of_swap firstBody held.swap).append
    (secondCall.append (of_swap secondBody held.swap)))⟩

end Crypto.X25519.Ladder.X86_64
