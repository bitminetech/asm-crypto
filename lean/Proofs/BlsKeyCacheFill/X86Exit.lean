import Proofs.BlsKeyCacheFill.X86Restore
import Proofs.BlsKeyCacheFill.X86EntryPath

namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : Cpu} {r : Request} {i : Nat}

open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.BlsG1Uncompress.ARM64 (word_of_same_cells)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
variable {origin : Cpu} {base : Word}

def zeroed (s : Cpu) := execute success s
def exitState (s : Cpu) := execute restore s

def Saved (origin s : Cpu) := ∀ p, (layoutAt origin).savedArea.Contains p →
  (byteView s.mem).cells p = (savedMemory origin).cells p

theorem save_valid (good : (layoutAt origin).Good) : (layoutAt origin).savedArea.Valid :=
  good.extent _ _ (by change 2664+48 ≤ 2712;decide)

open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register)
open Crypto.BlsG1Mul.Standard.X86_64 (entrySaved parentTrace)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority data_grants_append)
open Crypto.Baseline (Authority)

theorem success_bytes : success = [clearEax] := by decide +kernel

theorem zero_effect (s : Cpu) (live : s.ms = none) :
    let t := zeroed s
    t.regs.get .rax = 0#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧ t.ms = none := by
  simp only [zeroed,success_bytes,clearEax,execute,List.foldl_cons,List.foldl_nil,clear_register _ _ live]
  simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne,live]

theorem exit_eq (s : Cpu) : exitState s = execute leaveFrame (zeroed s) := by
  rw [exitState,restore_split,execute_append];rfl

theorem exit_effect (h : Saved origin s) (good : (layoutAt origin).Good)
    (sp : s.regs.get .rsp = (layoutAt origin).low) (live : s.ms = none)
    (target : canonical (origin.mem.readSize .q (origin.regs.get .rsp)) = true)
    (link : s.mem.readSize .q (origin.regs.get .rsp) = origin.mem.readSize .q (origin.regs.get .rsp)) :
    Returned origin (zeroed s) (exitState s) := by
  rw [exit_eq]
  obtain ⟨_,stack,m,run⟩ := zero_effect s live
  have eq : (layoutAt origin).savedArea = entrySaved origin := by rw [good.saved_eq];rfl
  refine restore_effect _ _ ⟨stack.trans sp,run,target,by rw [m,link],by rw [←eq];exact save_valid good,?_⟩
  intro p hp
  rw [←eq] at hp
  rw [m]
  simpa [savedMemory,byteView,Arm64.Memory.ofFn] using h p hp

theorem exit_path {a : Authority} (site : s.rip = base+480#64)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (live : s.ms = none) (h : Returned origin (zeroed s) (exitState s))
    (read : ∀ i < 56, canonical (s.regs.get .rsp+152#64+BitVec.ofNat 64 i) = true ∧
      a.readable (s.regs.get .rsp+152#64+BitVec.ofNat 64 i)) :
    LinkedReplay (mainFamily base) a s (parentTrace restore s) (exitState s) := by
  refine fragment_replay fragments.2.2.2.2.2.2.2.2.2.2.2.2 site code rights ?_ h.live
  rw [restore_split,data_grants_append]
  obtain ⟨_,sp,_,run⟩ := zero_effect s live
  exact ⟨by rw [success_bytes];exact ⟨⟨[],rfl,by simp⟩,trivial⟩,
    restore_data (zeroed s) a run (by rw [sp];exact read)⟩

end Crypto.BlsKeyCacheFill.X86_64
