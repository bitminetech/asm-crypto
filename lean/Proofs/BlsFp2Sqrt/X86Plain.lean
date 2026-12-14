import Proofs.BlsFp2Sqrt.X86CompareRun

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def Plain (i : Instr) : Prop := ∀ s : Cpu, s.ms = none →
    wrapperObserves s i = some [] ∧ (step i s).ms = none ∧ (step i s).rip = s.rip+BitVec.ofNat 64 i.len

theorem plain_allowed {base : Val} (c : Invocation base) {off : Nat} {s : Cpu} {ops : List Instr}
    (safe : ∀ i ∈ ops, Plain i) (endAt : off+(ops.map Instr.len).sum ≤ byteLength instructionBytes)
    (pc : s.rip = base+BitVec.ofNat 64 off) (live : s.ms = none) :
    AllowedPacket base c.authority off ops s (setupTrace s.rip ops) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨rfl,rfl⟩
  | cons i tail ih =>
    obtain ⟨seen, alive, next⟩ := safe i List.mem_cons_self s live
    have nextPC : (step i s).rip = base+BitVec.ofNat 64 (off+i.len) := by
      rw [next, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have room : off+i.len+(tail.map Instr.len).sum ≤ byteLength instructionBytes := by
      simp only [List.map_cons,List.sum_cons] at endAt
      omega
    have limits : PermittedAccesses c.authority s i [] := ⟨fetch_rights c pc (by omega), by simp⟩
    have trace : setupTrace s.rip (i::tail) = (s.rip,i,[]) :: setupTrace (step i s).rip tail := by
      rw [next]; rfl
    exact ⟨[],_,pc,live,seen,limits,trace,
      ih (fun j h => safe j (List.mem_cons_of_mem _ h)) room nextPC alive⟩

theorem plain_run {base : Val} {c : Invocation base} {off : Nat} {s : Cpu} {ops : List Instr}
    (ctx : Context c s) (cert : CodePacket off ops) (safe : ∀ i ∈ ops, Plain i)
    (endAt : off+(ops.map Instr.len).sum ≤ byteLength instructionBytes)
    (pc : s.rip = base+BitVec.ofNat 64 off) (live : s.ms = none) :
    LinkedReplay (family base) c.authority s (setupTrace s.rip ops) (execute ops s) :=
  wrapper_run c cert (loaded_wrapper_view (ctx.loaded .wrapper)) (plain_allowed c safe endAt pc live)

end Crypto.BlsFp2Sqrt.X86_64
