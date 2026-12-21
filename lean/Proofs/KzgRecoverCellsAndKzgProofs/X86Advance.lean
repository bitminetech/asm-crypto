import Proofs.BlsXmd.X86Operations
import Proofs.KzgRecoverCellsAndKzgProofs.X86Bank
import Proofs.KzgRecoverCellsAndKzgProofs.X86Front

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (code)
open Crypto.Kzg.BatchImages.X86_64
open Crypto.Poly1305.X86_64 (load_word_effect save_word_effect)
open Crypto.BlsXmd.X86_64 (addRI)
def beginChecks (s : Cpu) := execute (code .advance) s
def loadCount (s : Cpu) := s.mem.readSize .q (s.regs.get .rbp + 16)

theorem advance (s : Cpu) (live : s.ms = none) :
    let t := beginChecks s
    t.rip = s.rip + 12#64 ∧
    bank t = {bank s with work := (bank s).work + 8} ∧
    t.regs.get .rax = loadCount s ∧ t.mem = s.mem.writeSize .q (s.regs.get .rsp) (loadCount s) ∧ t.ms = none := by
  simp only [beginChecks,code,execute,List.foldl_cons,List.foldl_nil]
  rw [addRI _ _ _ _ live,load_word_effect _ _ _ _ _ (by exact live),
    save_word_effect _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [bank,loadCount,Regs.get_set_ne,BitVec.add_assoc,live]

#print axioms advance
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
