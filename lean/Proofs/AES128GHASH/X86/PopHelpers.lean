import Proofs.AES128GHASH.X86.BodyPaths
import Proofs.AES128GHASH.X86.Serial

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (CodeAuthority loadWord load_word_effect move)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister popInstruction returnSlots restoreSlot
  releaseFrame release_step pop_step)

def popTrace : List (GPR × Nat) → Val → List DataAccess
  | [], sp => [⟨false, sp, 8⟩]
  | _ :: rest, sp => ⟨false, sp, 8⟩ :: popTrace rest (sp + 8#64)

theorem pop_trace (items : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (notRsp : ∀ x ∈ items, x.1 ≠ .rsp) :
    dataTrace (items.map popInstruction ++ [⟨.ret, 1⟩]) s = popTrace items (s.regs.get .rsp) := by
  induction items generalizing s with
  | nil => rfl
  | cons item rest ih =>
    have active : (restoreSlot s item).ms = none := live
    change [⟨false, s.regs.get .rsp, 8⟩] ++ dataTrace (rest.map popInstruction ++ [⟨.ret, 1⟩])
      (X86.step (popInstruction item) s) = _
    rw [pop_step s item live, ih _ active (fun x h => notRsp x (List.mem_cons_of_mem _ h))]
    have other := notRsp item (List.mem_cons_self ..)
    simp only [popTrace, restoreSlot, Regs.get_set_ne _ _ _ _ other, Regs.get_set_same,
      List.cons_append, List.nil_append]

end AES128GHASH.X86_64
