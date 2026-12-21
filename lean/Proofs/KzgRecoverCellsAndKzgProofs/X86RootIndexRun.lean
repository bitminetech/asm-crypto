import Proofs.KzgRecoverCellsAndKzgProofs.X86RootIndexLink

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.RootIndex
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.KzgBitReversal (reverseWordLoop)

theorem rev_run {c : Context} (n : Nat) (small : n < 12)
    (s : Cpu) (live : s.ms = none) (pc : s.rip = c.base+513#64)
    (count : s.regs.get .rcx = BitVec.ofNat 64 (n+1))
    (can : canonical (c.base+513#64) = true)
    (image : Installed c s) :
    ∃ t, LinkedReplay (family c.adx c.base) c.auth s (revLog (c.base + 424#64) (n+1)) t ∧
      t.rip = c.base + 533#64 ∧ Stable s t ∧
      t.regs.get .rsi = reverseWordLoop (n+1) (s.regs.get .rax) (s.regs.get .rsi) := by
  have e : c.base + 424#64 + 89#64 = c.base + 513#64 := by rw [BitVec.add_assoc]; rfl
  have d : c.base + 424#64 + 109#64 = c.base + 533#64 := by rw [BitVec.add_assoc];rfl
  have pos : canonical (c.base + 424#64 + 89#64) = true := e.symm ▸ can
  induction n generalizing s with
  | zero =>
    obtain ⟨addr,stable,_,_,value⟩ := reverse_iteration s live ⟨0,small⟩ count (pc.trans e.symm) pos
    have link := arithmetic_linked (linked c.adx) pc image c.text
      (reverse_form _ (.inr rfl)) stable.live
    rw [pc] at link
    rw [revLog,revLog,List.append_nil,show c.base + 424#64 + 89 = c.base + 513#64 from e]
    exact ⟨_,link,addr.trans d,stable,value⟩
  | succ n ih =>
    obtain ⟨addr,stable,k,src,acc⟩ := reverse_iteration s live ⟨n+1,small⟩ count (pc.trans e.symm) pos
    have link := arithmetic_linked (linked c.adx) pc image c.text
      (reverse_form _ (.inr rfl)) stable.live
    rw [pc] at link
    have again : (execute reverseBody s).rip = c.base+513#64 := by simpa [e] using addr
    have loaded' : Installed c (execute reverseBody s) := by
      unfold Installed loaded
      rw [stable.mem]
      exact image
    obtain ⟨t,run,pos,same,out⟩ := ih (by omega) _ stable.live again k loaded'
    rw [src,acc] at out
    rw [revLog,show c.base + 424#64 + 89 = c.base + 513#64 from e]
    exact ⟨t,link.append run,pos,stable.trans same,out⟩

#print axioms rev_run
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.RootIndex
