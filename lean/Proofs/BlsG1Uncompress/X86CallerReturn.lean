import Proofs.BlsG1Uncompress.X86CallerEntry
import Proofs.BlsG1Uncompress.X86ProfileReturn

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (DataByte Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (enteredFrame frame_saved_memory frame_saved_word pushedMemory
  savedBase savedOffset)

theorem caller_link_readonly {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (j : Nat) (bound : j < 8) :
    let p := s.regs.get .rsp + BitVec.ofNat 64 j
    (callerScope fast base s).shared p ∧ ¬(callerAuthority fast base s rights).writable p := by
  have hit := caller_region_contains_offset (callerLink s) resources.linkValid j bound
  exact ⟨Or.inr (Or.inl hit), fun h => resources.separate _ h.2 (Or.inr (Or.inl hit))⟩

theorem caller_link_kept {fast : Bool} {base : Val} {s t : Cpu} {rights : Authority} {events}
    (resources : CallerResources fast base rights s)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base s rights) s events t) :
    t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  change t.mem.readN _ 8 = s.mem.readN _ 8
  exact Mem.readN_congr _ _ _ _ (fun j fits => path.keeps_unwritable _ (caller_link_readonly resources j fits).2)

theorem caller_return_read {fast : Bool} {base : Val} {s t : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64) :
    ∀ i ≤ 6, ∀ p, DataByte
      ⟨false, t.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ (callerAuthority fast base s rights).readable p := by
  intro i fits p hit
  obtain ⟨j, bound, rfl⟩ := hit
  change j < 8 at bound
  change canonical (t.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = true ∧ _
  have held : callerReadAt fast base s
      (t.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
    by_cases last : i = 6
    · subst i
      rw [stack, show s.regs.get .rsp - 264#64 + 216#64 + BitVec.ofNat 64 (8 * 6) =
        s.regs.get .rsp by bv_omega]
      exact .inr (.inl (caller_region_contains_offset (callerLink s) resources.linkValid j bound))
    · rw [stack, BitVec.add_assoc _ (BitVec.ofNat 64 (8 * i)), ← BitVec.ofNat_add]
      have address : s.regs.get .rsp - 264#64 + 216#64 + BitVec.ofNat 64 (8 * i + j) =
          (callerFrame s).base + BitVec.ofNat 64 (1320 + (8 * i + j)) := by
        change _ = s.regs.get .rsp - 1368#64 + _
        rw [BitVec.ofNat_add]; bv_omega
      rw [address]
      exact .inr (.inr (.inr (caller_region_contains_offset (callerFrame s) (caller_frame_valid resources)
        (1320 + (8 * i + j)) (by change _ < 1368; omega))))
  exact ⟨resources.canonicalBorrow _ held.protected, resources.readBorrow _ held, held.protected⟩

structure CallerABI (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  returnPC : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)
  live : t.ms = none

theorem caller_return_abi {fast : Bool} {base : Val} {s t : Cpu} {rights : Authority} {events}
    (resources : CallerResources fast base rights s)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base s rights) s events t)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (live : t.ms = none)
    (saved : ∀ i : Fin 6, t.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)))
    (ok : Bool) :
    CallerABI s (execute (ReturnLane ok) t) ∧
      (execute (ReturnLane ok) t).regs.get .rax = (if ok then 0#64 else 10#64) := by
  have atLink : t.regs.get .rsp + 216#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have link := caller_link_kept resources path
  have ret : canonical (t.mem.readSize .q (t.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [atLink, link]; exact resources.returnTarget
  obtain ⟨status, outStack, pc, _, still⟩ := return_effect ok t live ret
  refine ⟨⟨by simpa only [atLink] using outStack, by simpa only [atLink, link] using pc, ?_, still⟩, status⟩
  intro i
  rw [return_saved ok t live ret, stack,
    show s.regs.get .rsp - 264#64 + 216#64 = savedBase s by unfold savedBase; bv_omega]
  have word := frame_saved_word .key s i
  rw [frame_saved_memory] at word
  exact (saved i).trans word

theorem caller_return_target {fast : Bool} {base : Val} {s t : Cpu} {rights : Authority} {events}
    (resources : CallerResources fast base rights s)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base s rights) s events t)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64) :
    canonical (t.mem.readSize .q (t.regs.get .rsp + 216#64 + 48#64)) = true := by
  rw [show t.regs.get .rsp + 216#64 + 48#64 = s.regs.get .rsp by rw [stack]; bv_omega,
    caller_link_kept resources path]
  exact resources.returnTarget

theorem caller_wrapper_target {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (offset : Nat)
    (bound : offset < Crypto.Keccak256.byteLength (profileWrapperBytes fast)) :
    canonical (base + BitVec.ofNat 64 offset) = true := (caller_wrapper_code resources).2.code offset bound |>.1

theorem caller_schedule {fast : Bool} {base : Val} {s t : Cpu} {rights : Authority} {events}
    (resources : CallerResources fast base rights s)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base s rights) s events t)
    (env : Environment (callerScope fast base s)) :
    ∃ m, LinkedSchedule (completeFamily fast base) rights env 0 s events {t with mem := m} ∧
      KeepsBorrowed (callerScope fast base s) t.mem.read m.read ∧
      ∀ e ∈ events, CallAccess (callerScope fast base s) (ReportedAccess e.1 e.2.1 e.2.2) :=
  schedule_on_caller path env (fun _ h => Or.inl (Or.inr (Or.inr (Or.inl h))))
    (fun i j fits => Or.inl (Or.inr (Or.inr (Or.inl (caller_code_borrowed resources i j fits)))))

end Crypto.BlsG1Uncompress.X86_64
