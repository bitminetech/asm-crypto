import Proofs.BlsAggregateKeys.RISCVBranches
import Proofs.BlsAggregateKeys.RISCVAddSpace
namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay Loaded fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (copyWords)

def moving (s : CPU) := execute copyStart s
def moved (s : CPU) := copied (moving s) 18
def moveTrace (s : CPU) := observations copyStart s ++ transferTrace (moving s) 18

theorem move_path (entry s : CPU) (code : Loaded (imagesAt entry) s.mem) (exec : Executable entry s)
    (pc : s.pc = entry.pc + 154#64)
    (d : (pointRegion (s.reg 2)).Valid) (r : (pointRegion (s.reg 2 + 240#64)).Valid)
    (apart : (pointRegion (s.reg 2)).Disjoint (pointRegion (s.reg 2 + 240#64)))
    (read : Read s (s.reg 2 + 240#64) 18) (write : Write s (s.reg 2) 18) :
    Replay (imagesAt entry) s (moveTrace s) (moved s) ∧
    (moved s).mem = copyWords s.mem (s.reg 2) (s.reg 2+240#64) 18 ∧
    ∀ n ≤ 18, Copied (moving s) (copied (moving s) n) n := by
  obtain ⟨src,dst,lim,sp,out,key,cnt,mem,site⟩ := vector_start s
  have start := fragment_replay (repeat_sites entry).1 pc code exec (by exact ⟨rfl,rfl,rfl,trivial⟩)
  have proof := copy_prefix (execute copyStart s) (by rw [dst,lim])
    (by rw [dst];exact d) (by rw [src];exact r) (by rw [dst,src];exact apart)
  have atLoop : (execute copyStart s).pc = entry.pc+160#64 := by rw [site,pc,BitVec.add_assoc];rfl
  have run := transfer_path entry _ (start.keeps_code code) (start.keeps_exec exec) atLoop
    (by rw [src,dst,mem];exact fun i h => ⟨read i h,write i h⟩) proof 18 le_rfl
  refine ⟨start.append run,?_,proof⟩
  rw [moved,moving,(proof 18 le_rfl).memory,src,dst,mem]

end Crypto.BlsAggregateKeys.RISCV64
