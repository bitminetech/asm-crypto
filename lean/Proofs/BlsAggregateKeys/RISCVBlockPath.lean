import Proofs.BlsAggregateKeys.RISCVInitPath
namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded checkFragment)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix roundCopy)

set_option maxRecDepth 16000
set_option maxHeartbeats 4400000

abbrev Executable (entry s : CPU) :=
  Crypto.Poly1305.RISCV64.CodeGrants ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s

def Read (s : CPU) (p : BitVec 64) (n : Nat) := ∀ i < n,
  (Access.read (p + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

def Write (s : CPU) (p : BitVec 64) (n : Nat) := ∀ i < n,
  (Access.write (p + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

def initXTrace (s : CPU) :=
  observations setX s ++ blockTrace (execute setX s) 6

theorem initX_path (entry s : CPU) (loaded : Loaded (imagesAt entry) s.mem)
    (exec : Executable entry s) (pc : s.pc = entry.pc + 44#64)
    (read : Read s (s.pc+24164#64) 6) (write : Write s (s.reg 2#5+0#64) 6) :
    Replay (imagesAt entry) s (initXTrace s) (initX s) := by
  have start : DataGrants setX s := by
    simp (config := {decide := true}) [setX_bytes,firstKey,startX,startY,DataGrants,Op.accesses,
      scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses]
  have path := fragment_replay (fragments entry).2.1 pc loaded exec start
  have checked : checkFragment (imagesAt entry) .main 62 roundCopy = true := by
    rw [← writeX_bytes]
    exact (fragments entry).2.2.1
  obtain ⟨src,dst,mem,sp,site,num,rest⟩ := first_start s
  have next : (execute setX s).pc = entry.pc + 62#64 := by rw [site,pc,BitVec.add_assoc];rfl
  refine path.append (copy_prefix_replay checked false _ (path.keeps_code loaded)
    (path.keeps_exec exec) next num ?_ 6 (by decide))
  intro i lt
  rw [src,dst,mem]
  exact ⟨read i lt,write i lt⟩

def initYTrace (s : CPU) :=
  observations setY s ++ blockTrace (execute setY s) 6

theorem initY_path (entry s : CPU) (loaded : Loaded (imagesAt entry) s.mem)
    (exec : Executable entry s) (pc : s.pc = entry.pc + 80#64)
    (read : Read s (s.pc+24128#64) 6) (write : Write s (s.reg 2#5+48#64) 6) :
    Replay (imagesAt entry) s (initYTrace s) (initY s) := by
  have start : DataGrants setY s := by
    simp (config := {decide := true}) [setY_bytes,firstKey,startX,startY,DataGrants,Op.accesses,
      scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses]
  have path := fragment_replay (fragments entry).2.2.2.1 pc loaded exec start
  have checked : checkFragment (imagesAt entry) .main 98 roundCopy = true := by
    rw [← writeY_bytes]
    exact (fragments entry).2.2.2.2.1
  obtain ⟨src,dst,mem,sp,site,num,rest⟩ := second_start s
  have next : (execute setY s).pc = entry.pc + 98#64 := by rw [site,pc,BitVec.add_assoc];rfl
  refine path.append (copy_prefix_replay checked false _ (path.keeps_code loaded)
    (path.keeps_exec exec) next num ?_ 6 (by decide))
  intro i lt
  rw [src,dst,mem]
  exact ⟨read i lt,write i lt⟩

def writtenTrace (s : CPU) :=
  observations commitArgs s ++ blockTrace (execute commitArgs s) 18

theorem written_path (entry s : CPU) (loaded : Loaded (imagesAt entry) s.mem)
    (exec : Executable entry s) (pc : s.pc = entry.pc + 182#64)
    (read : Read s (s.reg 2#5) 18) (write : Write s (s.reg 18#5) 18) :
    Replay (imagesAt entry) s (writtenTrace s) (written s) := by
  have start : DataGrants commitArgs s := by
    simp (config := {decide := true}) [commitArgs_bytes,firstKey,startX,startY,DataGrants,Op.accesses,
      scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses]
  have path := fragment_replay (fragments entry).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pc loaded exec start
  have checked : checkFragment (imagesAt entry) .main 188 roundCopy = true := by
    rw [← output_bytes]
    exact (fragments entry).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨src,dst,mem,sp,site,num,rest⟩ := output_start s
  have next : (execute commitArgs s).pc = entry.pc + 188#64 := by rw [site,pc,BitVec.add_assoc];rfl
  refine path.append (copy_prefix_replay checked true _ (path.keeps_code loaded)
    (path.keeps_exec exec) next num ?_ 18 (by decide))
  intro i lt
  rw [src,dst,mem]
  exact ⟨read i lt,write i lt⟩

def initZTrace (s : CPU) := observations setZ s ++ zeroTrace (execute setZ s) 6

theorem initZ_path (entry s : CPU) (loaded : Loaded (imagesAt entry) s.mem)
    (exec : Executable entry s) (pc : s.pc = entry.pc + 116#64)
    (write : Write s (s.reg 2#5+96#64) 6) :
    Replay (imagesAt entry) s (initZTrace s) (initZ s) := by
  have start : DataGrants setZ s := by
    simp (config := {decide := true}) [setZ_bytes,startZ,DataGrants,Op.accesses,
      scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses]
  have path := fragment_replay (fragments entry).2.2.2.2.2.1 pc loaded exec start
  obtain ⟨dst,mem,sp,site,num,rest⟩ := clear_start s
  have next : (execute setZ s).pc = entry.pc + 122#64 := by rw [site,pc,BitVec.add_assoc];rfl
  refine path.append (zero_path _ _ (path.keeps_code loaded) (path.keeps_exec exec) next num ?_ 6 (by decide))
  rw [dst,mem]
  exact write

end Crypto.BlsAggregateKeys.RISCV64
