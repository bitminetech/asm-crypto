import Proofs.BlsSkToPk.RISCVSetupEvents

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (Op observations execute)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsSkToPk.Image (riscvInstructions)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

def WordGrants (s : CPU) (src dst : Addr) (n : Nat) :=
  ∀ i < n,
    (Access.read (src + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
    (Access.write (dst + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

theorem rights_after {entry s t : CPU} {e} (p : Replay (imagesAt entry) s e t)
    (g : CodeGrants riscvInstructions entry.pc s) : CodeGrants riscvInstructions entry.pc t := by
  refine ⟨g.align,?_⟩
  simpa only [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm p.keeps_permissions]
    using g.executable

theorem WordGrants.after {entry s t : CPU} {e} {a b : Addr} {n : Nat}
    (g : WordGrants s a b n) (p : Replay (imagesAt entry) s e t) : WordGrants t a b n :=
  fun i hi => ⟨p.keeps_access _ (g i hi).1,p.keeps_access _ (g i hi).2⟩

def generatorTrace (s : CPU) :=
  observations generatorSetup s ++ blockTrace (execute generatorSetup s) 12

theorem generator_path {entry s : CPU} (site : s.pc = entry.pc+42#64)
    (code : Loaded (imagesAt entry) s.mem) (exec : CodeGrants riscvInstructions entry.pc s)
    (g : WordGrants s (entry.pc+25648#64) (s.reg 2#5+32#64) 12) :
    Replay (imagesAt entry) s (generatorTrace s) (generatorDone s) := by
  obtain ⟨src,dst,_,_,pc,count,_⟩ := generator_start s
  have head := fragment_replay (fragments entry).2.2.2.1 site code exec (generatorSetup_events s).1
  have check := (fragments entry).2.2.2.2.1
  rw [copy_bytes.1] at check
  apply head.append
  apply copy_prefix_replay check true _ (head.keeps_code code) (rights_after head exec) _ count _ _ (by decide)
  · rw [pc,site,BitVec.add_assoc];rfl
  · rw [src,dst,site,BitVec.add_assoc]
    exact g.after head

theorem generator_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    generatorTrace s = generatorTrace t := by
  obtain ⟨x,y,_,_,pos,c,_⟩ := generator_start s
  obtain ⟨x',y',_,_,pos',c',_⟩ := generator_start t
  rw [generatorTrace,generatorTrace,(generatorSetup_events s).2,(generatorSetup_events t).2,pc]
  rw [block_public true (by rw [pos,pos',pc]) (by rw [y,y',sp]) (by rw [x,x',pc]) c c' 12 (by decide)]

def oneTrace (s : CPU) :=
  observations oneSetup s ++ blockTrace (execute oneSetup s) 6

theorem one_path {entry s : CPU} (site : s.pc = entry.pc+76#64)
    (code : Loaded (imagesAt entry) s.mem) (exec : CodeGrants riscvInstructions entry.pc s)
    (g : WordGrants s (entry.pc+25216#64) (s.reg 2#5+128#64) 6) :
    Replay (imagesAt entry) s (oneTrace s) (oneDone s) := by
  obtain ⟨src,dst,_,_,pc,count,_⟩ := one_start s
  have head := fragment_replay (fragments entry).2.2.2.2.2.1 site code exec (oneSetup_events s).1
  have check := (fragments entry).2.2.2.2.2.2.1
  rw [copy_bytes.2] at check
  apply head.append
  apply copy_prefix_replay check false _ (head.keeps_code code) (rights_after head exec) _ count _ _ (by decide)
  · rw [pc,site,BitVec.add_assoc];rfl
  · rw [src,dst,site,BitVec.add_assoc]
    exact g.after head

theorem one_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    oneTrace s = oneTrace t := by
  obtain ⟨x,y,_,_,pos,c,_⟩ := one_start s
  obtain ⟨x',y',_,_,pos',c',_⟩ := one_start t
  rw [oneTrace,oneTrace,(oneSetup_events s).2,(oneSetup_events t).2,pc]
  rw [block_public false (by rw [pos,pos',pc]) (by rw [y,y',sp]) (by rw [x,x',pc]) c c' 6 (by decide)]

end Crypto.BlsSkToPk.RISCV64
