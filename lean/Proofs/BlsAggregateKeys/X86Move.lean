import Proofs.BlsAggregateKeys.X86Branches
import Proofs.BlsAggregateKeys.X86AddSpace
import Proofs.BlsAggregateKeys.X86Reverse
namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
open Crypto.BlsG1Double (pointRegion)
open Crypto.X86_64 (byteView)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

def moving (s : Cpu) := execute copyStart s
def moved (s : Cpu) := copied (moving s) 18
def moveTrace (s : Cpu) := parentTrace copyStart s ++ transferTrace (moving s) 18

theorem move_path (base : Val) (s : Cpu) (a : Authority) (pc : s.rip = base+257#64)
    (code : loaded instructions base s) (auth : CodeAuthority instructions base a)
    (live : s.ms = none) (target : canonical (base+262#64) = true)
    (d : (pointRegion (dst s)).Valid) (r : (pointRegion (src s)).Valid)
    (apart : (pointRegion (dst s)).Disjoint (pointRegion (src s)))
    (read : ∀ i < 18, ReadWord a (src s + BitVec.ofNat 64 (8 * i)))
    (write : ∀ i < 18, WriteWord a (dst s + BitVec.ofNat 64 (8 * i))) :
    LinkedReplay (mainFamily base) a s (moveTrace s) (moved s) ∧
    byteView (moved s).mem = reverseCopy (byteView s.mem) (dst s) (src s) ∧
    ∀ n ≤ 18, Copied (moving s) (copied (moving s) n) n := by
  obtain ⟨num,sp,out,key,cnt,mem,site,ok⟩ := vector_start s live
  have start := fragment_replay copy_sites.1 pc code auth ⟨⟨[],rfl,by simp⟩,trivial⟩ ok
  have atLoop : (execute copyStart s).rip = base+262#64 := by rw [site,pc,BitVec.add_assoc];rfl
  have y : dst (execute copyStart s) = dst s := sp
  have x : src (execute copyStart s) = src s := congrArg (· + 288#64) sp
  have proof := copy_prefix _ num ok (by rw [atLoop];exact target) (by rw [y];exact d)
    (by rw [x];exact r) (by rw [y,x];exact apart)
  have run := transfer_path base a _ (start.keeps_code ⟨auth.code,auth.separate⟩ code) auth atLoop
    (by rw [x,y];exact fun i h => ⟨read i h,write i h⟩) proof 18 le_rfl
  refine ⟨start.append run,?_,proof⟩
  rw [moved,moving,(proof 18 le_rfl).memory,x,y,mem];rfl

end Crypto.BlsAggregateKeys.X86_64
