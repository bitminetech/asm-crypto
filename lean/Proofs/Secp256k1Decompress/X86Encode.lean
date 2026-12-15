import Proofs.Secp256k1Decompress.X86AffineRun
import Proofs.Secp256k1PublicKey.X86SerializeStoreGrants

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted loadWord load_word_effect load_word_accesses readWord)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.Secp256k1.PublicKey.X86_64 (coordinateOutput)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

def coordinateSource (off len : Nat) : List Instr :=
  [loadWord .r8 .rsp (BitVec.ofNat 64 off) len,
   loadWord .r9 .rsp (BitVec.ofNat 64 (off + 8)) len,
   loadWord .r10 .rsp (BitVec.ofNat 64 (off + 16)) len,
   loadWord .r11 .rsp (BitVec.ofNat 64 (off + 24)) len]

def emitCoordinate (off len dst : Nat) := coordinateSource off len ++ coordinateOutput dst
def endCode : List Instr := [⟨.mov .d (.reg .rax) (.imm 0), 5⟩]
def serializeCode := (emitCoordinate 96 5 0 ++ emitCoordinate 128 8 32) ++ endCode

theorem serialize_checked : checkFragment 56 serializeCode = true := by decide +kernel

structure CoordinateLoaded (off len : Nat) (s t : Cpu) : Prop where
  words : limbs t = readLimbs s.mem (s.regs.get .rsp + BitVec.ofNat 64 off)
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  pc : t.rip = s.rip + (BitVec.ofNat 64 len + (BitVec.ofNat 64 len + (BitVec.ofNat 64 len + BitVec.ofNat 64 len)))
  live : t.ms = s.ms

theorem coordinate_loaded (s : Cpu) (off len : Nat) (live : s.ms = none) :
    CoordinateLoaded off len s (execute (coordinateSource off len) s) := by
  simp only [coordinateSource, execute, List.foldl_cons, List.foldl_nil, load_word_effect, live]
  constructor <;> simp (config := {decide := true}) [limbs, readLimbs, Regs.get_set_ne,
    Regs.get_set_same, BitVec.ofNat_add, BitVec.add_assoc, live]

private theorem one_load {a : Authority} (s : Cpu) (r : GPR) (off : Val) (len : Nat)
    (grant : DataPermitted a (readWord (s.regs.get .rsp + off))) :
    DataGrants a [loadWord r .rsp off len] s := by
  refine ⟨⟨[readWord (s.regs.get .rsp + off)], ?_, ?_⟩, trivial⟩
  · rw [ordinary_access _ _ rfl, load_word_accesses]
  · intro acc member
    have same : acc = readWord (s.regs.get .rsp + off) := List.mem_singleton.mp member
    subst acc
    exact grant

/-- The coordinate load needs only the four declared stack-word read grants. -/
theorem coordinate_source_grants {a : Authority} (s : Cpu) (off len : Nat) (live : s.ms = none)
    (grant : ∀ i < 4, DataPermitted a (readWord (s.regs.get .rsp + BitVec.ofNat 64 (off + 8 * i)))) :
    DataGrants a (coordinateSource off len) s := by
  let a1 := {s with regs := s.regs.set .r8 (s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 off)), rip := s.rip + BitVec.ofNat 64 len}
  let a2 := {a1 with regs := a1.regs.set .r9 (a1.mem.readSize .q (a1.regs.get .rsp + BitVec.ofNat 64 (off + 8))), rip := a1.rip + BitVec.ofNat 64 len}
  let a3 := {a2 with regs := a2.regs.set .r10 (a2.mem.readSize .q (a2.regs.get .rsp + BitVec.ofNat 64 (off + 16))), rip := a2.rip + BitVec.ofNat 64 len}
  change DataGrants a ([loadWord .r8 .rsp (BitVec.ofNat 64 off) len] ++
    ([loadWord .r9 .rsp (BitVec.ofNat 64 (off + 8)) len] ++
    ([loadWord .r10 .rsp (BitVec.ofNat 64 (off + 16)) len] ++
    [loadWord .r11 .rsp (BitVec.ofNat 64 (off + 24)) len]))) s
  rw [data_grants_append]
  refine ⟨one_load _ _ _ _ (by simpa using grant 0 (by decide)), ?_⟩
  change DataGrants a (_ ++ _) (step (loadWord .r8 .rsp (BitVec.ofNat 64 off) len) s)
  rw [show step (loadWord .r8 .rsp (BitVec.ofNat 64 off) len) s = a1 from load_word_effect _ _ _ _ _ live,
    data_grants_append]
  refine ⟨one_load _ _ _ _ (by simpa [a1, Regs.get_set_ne] using grant 1 (by decide)), ?_⟩
  change DataGrants a (_ ++ _) (step (loadWord .r9 .rsp (BitVec.ofNat 64 (off + 8)) len) a1)
  rw [show step (loadWord .r9 .rsp (BitVec.ofNat 64 (off + 8)) len) a1 = a2 from load_word_effect _ _ _ _ _ live,
    data_grants_append]
  refine ⟨one_load _ _ _ _ (by simpa [a2, a1, Regs.get_set_ne] using grant 2 (by decide)), ?_⟩
  change DataGrants a [_] (step (loadWord .r10 .rsp (BitVec.ofNat 64 (off + 16)) len) a2)
  rw [show step (loadWord .r10 .rsp (BitVec.ofNat 64 (off + 16)) len) a2 = a3 from load_word_effect _ _ _ _ _ live]
  exact one_load _ _ _ _ (by simpa [a3, a2, a1, Regs.get_set_ne] using grant 3 (by decide))


end Crypto.Secp256k1.Decompress.X86_64
