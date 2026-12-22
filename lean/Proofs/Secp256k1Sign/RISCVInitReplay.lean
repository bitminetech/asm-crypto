import Proofs.Secp256k1Sign.RISCVInitTrace

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations observations_append)

set_option maxHeartbeats 4800000
set_option maxRecDepth 35000

attribute [local irreducible] runOps observations


open Crypto.RISCV64 (Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (DataGrants)

def privateState (s : CPU) := runOps (storeWords 424 2 2) s
def digestState (s : CPU) := runOps digestCode (privateState s)

structure InitialGrants (s : CPU) : Prop where
  write : StoreAccess s 424
  read : ∀ i < 32, (Access.read (Source.hash.address (privateState s) + BitVec.ofNat 64 i) .byte).permitted
    (privateState s).mem = true
  pool : Readable (privateState s).mem ((privateState s).reg 25)
  block : DataGrants seedBlock (digestState s)
  loop : KeyAccess (thirdState s)
  last : DataGrants constantsCode (materialState s)

private theorem next_code {base : Addr} {s t : CPU} {events} (code : BoundCode base s)
    (path : Replay (program base) s events t) (stack : t.reg 2 = s.reg 2) :
    BoundCode base t := by
  refine ⟨path.keeps_code code.loaded,path.keeps_exec (r := ()) code.exec,?_,code.tableAligned⟩
  unfold frame
  rw [stack]
  exact code.frameAligned

theorem initial_replay {base s} (h : SeedInputs s)
    (pc : s.pc = base + 460#64)
    (code : BoundCode base s) (g : InitialGrants s)
     :
    Replay (program base) s (initialEvents s) (initialState s) := by
  have p : Staged 424 2 2 s (privateState s) := store_effect 424 2 2 s
  have q : Digested (privateState s) (digestState s) := digest_effect h.digest
  have mid : (privateState s).pc = base + 468#64 := by rw [p.pc,pc,BitVec.add_assoc];rfl
  have high : (digestState s).pc = base + 898#64 := by rw [q.pc,mid,BitVec.add_assoc];rfl
  have first := private_store_replay pc code.loaded code.exec g.write
  have second := digest_replay mid (first.keeps_code code.loaded)
    (first.keeps_exec (r := ()) code.exec) g.read g.pool
  have front := first.append second
  have stack : (digestState s).reg 2 = s.reg 2 := by
    rw [q.stack]
    change (privateState s).regs[2] = s.regs[2]
    rw [p.saved]
  have block := seed_block_replay high (next_code code front stack) g.block
  have cut : runOps seedBlock (digestState s) = thirdState s := by
    simp only [seedBlock,digestState,privateState,thirdState,secondState,scalarState,seedScalarSetup,run_append]
  rw [cut] at block
  have emit : SeedWrite.Written (scalarState s) (secondState s) := SeedWrite.emit_effect _
  have pad : SeedPadded (secondState s) (thirdState s) := pad_effect _
  have start : (thirdState s).pc = base + 0x48c#64 := by
    rw [pad.pc,emit.pc,h.scalars.pc,pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have join := front.append block
  have code' := next_code code join (pad.stack.trans ((emit.saved 2 (by decide)).trans h.scalars.stack))
  have loop := key_replay h.cursor h.clear code' start g.loop 32 (by decide)
  have after := join.append loop
  have next : (materialState s).pc = base + 0x4a6#64 := by
    rw [(material_effect h).pc,pc,BitVec.add_assoc];rfl
  have last := constants_block_replay next (next_code code after (material_effect h).stack) g.last
  have path := after.append last
  simp only [initialState,initialEvents,materialState,thirdState,secondState,scalarState,
    seedScalarSetup,seedBlock,digestState,privateState,observations_append,run_append,List.append_assoc] at path ⊢
  exact path

end Crypto.Secp256k1.Sign.RISCV64
