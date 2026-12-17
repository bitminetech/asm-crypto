import Proofs.KzgG1Lincomb.X86Restore
import Proofs.KzgG1Lincomb.X86Session

namespace Crypto.Kzg.G1Lincomb.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : Cpu} {r : Request} {i : Nat}

open Crypto.Kzg.BatchInverse (Stack)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
def layoutAt (s : Cpu) : Stack := ⟨s.regs.get .rsp,88,1392,48⟩
def request (s : Cpu) (n size : Nat) : Request := ⟨s.regs.get .rdi,s.regs.get .rsi,s.regs.get .rdx,s.regs.get .rcx,s.regs.get .r8,n,size⟩

variable {origin : Cpu}

def savedMemory (s : Cpu) := byteView (Crypto.HMACSHA256.X86_64.pushedMemory s 6)

def exitState (s : Cpu) := execute leave s

def Saved (origin s : Cpu) := ∀ p, (layoutAt origin).savedArea.Contains p →
  (byteView s.mem).cells p = (savedMemory origin).cells p

theorem save_valid (good : FrameFit (layoutAt origin)) : (layoutAt origin).savedArea.Valid :=
  good.extent _ _ (by change 1432+48 ≤ 1480; decide)

open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register)
open Crypto.BlsG1Mul.Standard.X86_64 (entrySaved parentTrace)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority data_grants_append)
open Crypto.Baseline (Authority)

theorem exit_effect (h : Saved origin s) (good : FrameFit (layoutAt origin))
    (sp : s.regs.get .rsp = (layoutAt origin).low) (live : s.ms = none)
    (target : canonical (origin.mem.readSize .q (origin.regs.get .rsp)) = true)
    (link : s.mem.readSize .q (origin.regs.get .rsp) = origin.mem.readSize .q (origin.regs.get .rsp)) :
    RestoredFrame origin s (exitState s) := by
  have eq : (layoutAt origin).savedArea = entrySaved origin := by rw [good.saved_eq];rfl
  refine restore_effect _ _ ⟨sp,live,target,link,by rw [←eq];exact save_valid good,?_⟩
  intro p hp
  rw [←eq] at hp
  simpa [savedMemory,byteView,Arm64.Memory.ofFn] using h p hp

#print axioms exit_effect
end Crypto.Kzg.G1Lincomb.X86_64
