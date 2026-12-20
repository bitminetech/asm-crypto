import Proofs.BlsFastAggregateVerifyCached.RISCVInitPath

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants observations_length)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsCoreVerifyPoint.RISCV64 (cycleEvents cycle_length Grants)

def CanRead (s : CPU) (p : Addr) := ∀ i < 6,
  (Access.read (p + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

def CanWrite (s : CPU) (p : Addr) := ∀ i < 6,
  (Access.write (p + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

def initXTrace (s : CPU) := observations startX s ++ cycleEvents (execute startX s) 6

theorem initX_length (s : CPU) : (initXTrace s).length = 42 := by
  rw [initXTrace,List.length_append,observations_length,cycle_length]
  rfl

theorem initX_path {base : Addr} (s : CPU) (pc : s.pc = base + 74#64)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (read : CanRead s (base+16896#64)) (write : CanWrite s (s.reg 2#5+0#64)) :
    Replay base s (initXTrace s) (initX s) := by
  have data : DataGrants startX s := ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have path : Replay base s (observations startX s) (execute startX s) :=
    fragment_replay first_checked pc image entry data
  obtain ⟨next,code⟩ := path.keeps_code image entry
  obtain ⟨st,pool⟩ := startX_effect s
  have pos : (execute startX s).pc = base + 94#64 := by rw [st.pc,pc,BitVec.add_assoc];rfl
  have atPool : (execute startX s).reg 29#5 = base + 16896#64 := by
    rw [pool,pc,BitVec.add_assoc];rfl
  have g : Grants (execute startX s) 6 := by
    intro i hi
    rw [st.ptr,atPool,st.mem]
    exact ⟨read i hi,write i hi⟩
  exact path.append (block_linked copyX_checked _ pos next code st.count g 6 le_rfl)

def initYTrace (s : CPU) := observations startY s ++ cycleEvents (execute startY s) 6

theorem initY_length (s : CPU) : (initYTrace s).length = 41 := by
  rw [initYTrace,List.length_append,observations_length,cycle_length]
  rfl

theorem initY_path {base : Addr} (s : CPU) (pc : s.pc = base + 112#64)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (read : CanRead s (base+16896#64)) (write : CanWrite s (s.reg 2#5+48#64)) :
    Replay base s (initYTrace s) (initY s) := by
  have data : DataGrants startY s := ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  have path : Replay base s (observations startY s) (execute startY s) :=
    fragment_replay second_checked pc image entry data
  obtain ⟨next,code⟩ := path.keeps_code image entry
  obtain ⟨st,pool⟩ := startY_effect s
  have pos : (execute startY s).pc = base + 130#64 := by rw [st.pc,pc,BitVec.add_assoc];rfl
  have atPool : (execute startY s).reg 29#5 = base + 16896#64 := by
    rw [pool,pc,BitVec.add_assoc];rfl
  have g : Grants (execute startY s) 6 := by
    intro i hi
    rw [st.ptr,atPool,st.mem]
    exact ⟨read i hi,write i hi⟩
  exact path.append (block_linked copyY_checked _ pos next code st.count g 6 le_rfl)

def initZTrace (s : CPU) := observations startZ s ++ zeroEvents (execute startZ s) 6

theorem initZ_length (s : CPU) : (initZTrace s).length = 26 := by
  rw [initZTrace,List.length_append,observations_length,zero_length]
  rfl

theorem initZ_path {base : Addr} (s : CPU) (pc : s.pc = base + 148#64)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
     (write : CanWrite s (s.reg 2#5+96#64)) :
    Replay base s (initZTrace s) (initZ s) := by
  have data : DataGrants startZ s := ⟨rfl,rfl,trivial⟩
  have path : Replay base s (observations startZ s) (execute startZ s) :=
    fragment_replay third_checked pc image entry data
  obtain ⟨next,code⟩ := path.keeps_code image entry
  have st := startZ_effect s
  have pos : (execute startZ s).pc = base + 154#64 := by rw [st.pc,pc,BitVec.add_assoc];rfl
  refine path.append (zero_path _ pos next code st.count ?_ 6 le_rfl)
  have ptr : (execute startZ s).reg 30 = s.reg 2#5+96#64 := st.ptr
  rw [ptr,st.mem]
  exact write

#print axioms initX_length
#print axioms initX_path
#print axioms initY_length
#print axioms initY_path
#print axioms initZ_length
#print axioms initZ_path

end Crypto.BlsFastAggregateVerifyCached.RISCV64
