import Proofs.BlsKeyCacheFill.RISCVComparePath

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

open Crypto.RISCV64 (Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.BlsG1Mul.Standard.RISCV64 (roundCopy)

def Write (s : CPU) (p : Word) (n : Nat) := ∀ i < n,
  (Access.write (p+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

def tagWrite (s : CPU) := (Access.write (s.reg 26#5) .double).permitted s.mem = true

theorem valid_grant (s : CPU) (write : tagWrite s) : DataGrants validEntry s := by
  rw [store_bytes.2.1]
  unfold tagWrite at write
  simpa (config := {decide := true}) [storeStatus, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg] using write

theorem invalid_grant (s : CPU) (write : tagWrite s) : DataGrants invalidEntry s := by
  rw [store_bytes.2.2.1]
  unfold tagWrite at write
  simpa (config := {decide := true}) [storeStatus, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg] using write

def keyTrace (s : CPU) := (observations keyStart s ++ blockTrace (execute keyStart s) 6) ++
  observations branch (keyMove s)

theorem key_path (entry s : CPU) (code : Loaded (imagesAt entry) s.mem)
    (exec : Executable entry s) (site : s.pc = entry.pc+142#64)
    (buf : Buffers (s.reg 26#5+8#64) (s.reg 25#5) 6)
    (read : Read s (s.reg 25#5) 6) (write : Write s (s.reg 26#5+8#64) 6) :
    Replay (imagesAt entry) s (keyTrace s) (taggedKey s) := by
  let u := execute keyStart s
  have first : Replay (imagesAt entry) s (observations keyStart s) u :=
    fragment_replay (fragments entry).2.2.2.2.2.2.2.2.2.2.1 site code exec
      (by rw [copy_bytes.1];exact ⟨rfl,rfl,rfl,rfl,trivial⟩)
  have word := (fragments entry).2.2.2.2.2.2.2.2.2.2.2.1
  rw [copy_bytes.2.1] at word
  obtain ⟨_,m,p,source,target,count,_⟩ := key_head s
  have middle : Replay (imagesAt entry) u (blockTrace u 6) (keyMove s) :=
    copy_prefix_replay word false u (first.keeps_code code) (first.keeps_exec exec)
      (by rw [p,site,BitVec.add_assoc];rfl) count
      (by intro j hj;rw [source,target,m];exact ⟨read j hj,write j hj⟩) 6 (by decide)
  have path := first.append middle
  obtain ⟨keep,_,pc,_⟩ := key_move s buf
  have endAt : (keyMove s).pc = entry.pc+170#64 := by rw [pc,site,BitVec.add_assoc];rfl
  exact path.append (fragment_replay (fragments entry).2.2.2.2.2.2.2.2.2.2.2.2.1 endAt
    (path.keeps_code code) (path.keeps_exec exec) (by rw [store_bytes.1];exact ⟨rfl,trivial⟩))

def pointTrace (s : CPU) := (observations pointStart s ++ blockTrace (execute pointStart s) 12) ++
  observations validEntry (pointMove s)

theorem point_path (entry s : CPU) (code : Loaded (imagesAt entry) s.mem)
    (exec : Executable entry s) (site : s.pc = entry.pc+174#64)
    (buf : Buffers (s.reg 26#5+56#64) (s.reg 2#5) 12)
    (read : Read s (s.reg 2#5) 12) (write : Write s (s.reg 26#5+56#64) 12) (writeTag : tagWrite s) :
    Replay (imagesAt entry) s (pointTrace s) (taggedPoint s) := by
  let u := execute pointStart s
  have first : Replay (imagesAt entry) s (observations pointStart s) u :=
    fragment_replay (fragments entry).2.2.2.2.2.2.2.2.2.2.2.2.2.1 site code exec
      (by rw [copy_bytes.2.2.1];exact ⟨rfl,rfl,rfl,trivial⟩)
  have word := (fragments entry).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [copy_bytes.2.2.2] at word
  obtain ⟨_,m,p,source,target,count,_⟩ := point_head s
  have middle : Replay (imagesAt entry) u (blockTrace u 12) (pointMove s) :=
    copy_prefix_replay word true u (first.keeps_code code) (first.keeps_exec exec)
      (by rw [p,site,BitVec.add_assoc];rfl) count
      (by intro j hj;rw [source,target,m];exact ⟨read j hj,write j hj⟩) 12 (by decide)
  have path := first.append middle
  obtain ⟨keep,_,pc,_⟩ := point_move s buf
  have endAt : (pointMove s).pc = entry.pc+200#64 := by rw [pc,site,BitVec.add_assoc];rfl
  exact path.append (fragment_replay (fragments entry).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 endAt
    (path.keeps_code code) (path.keeps_exec exec) (valid_grant _ (by unfold tagWrite;rw [keep.entry];exact path.keeps_access _ writeTag)))

def commitTrace (s : CPU) := keyTrace s ++ if s.reg 10#5 = 0#64 then pointTrace (taggedKey s)
  else observations invalidEntry (taggedKey s)

structure StoreAccess (s : CPU) : Prop where
  key : Read s (s.reg 25#5) 6
  storeKey : Write s (s.reg 26#5+8#64) 6
  point : Read s (s.reg 2#5) 12
  storePoint : Write s (s.reg 26#5+56#64) 12
  tag : tagWrite s

theorem commit_path (entry s : CPU) (code : Loaded (imagesAt entry) s.mem)
    (exec : Executable entry s) (site : s.pc = entry.pc+142#64)
    (a : StoreAccess s)
    (key : Buffers (s.reg 26#5+8#64) (s.reg 25#5) 6)
    (point : Buffers (s.reg 26#5+56#64) (s.reg 2#5) 12) :
    Replay (imagesAt entry) s (commitTrace s) (commit s) := by
  have path := key_path entry s code exec site key a.key a.storeKey
  obtain ⟨h,_,p⟩ := key_step s key
  have tag : tagWrite (taggedKey s) := by
    unfold tagWrite;rw [h.entry];exact path.keeps_access _ a.tag
  by_cases yes : s.reg 10#5 = 0#64
  · rw [commitTrace,commit,if_pos yes,if_pos yes]
    rw [if_pos yes,site,BitVec.add_assoc] at p
    exact path.append (point_path entry (taggedKey s) (path.keeps_code code) (path.keeps_exec exec) p
      (by rw [h.entry,h.stack];exact point)
      (by rw [h.stack];exact fun i hi => path.keeps_access _ (a.point i hi))
      (by rw [h.entry];exact fun i hi => path.keeps_access _ (a.storePoint i hi)) tag)
  · rw [commitTrace,commit,if_neg yes,if_neg yes]
    rw [if_neg yes,site,BitVec.add_assoc] at p
    exact path.append (fragment_replay (fragments entry).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p
      (path.keeps_code code) (path.keeps_exec exec) (invalid_grant _ tag))

end Crypto.BlsKeyCacheFill.RISCV64
