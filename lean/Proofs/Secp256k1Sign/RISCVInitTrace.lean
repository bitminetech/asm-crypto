import Proofs.Secp256k1Sign.RISCVConstantTrace
import Proofs.Secp256k1Sign.RISCVMaterial

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations observations_append)

set_option maxHeartbeats 4800000
set_option maxRecDepth 35000

attribute [local irreducible] runOps observations


structure SetupPair (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  key : s.reg 9 = t.reg 9
  hash : s.reg 18 = t.reg 18
  pool : s.reg 25 = t.reg 25

theorem setup_public {s t : CPU} (h : SetupPair s t) (left : SeedInputs s) (right : SeedInputs t) :
    observations seedScalarSetup s = observations seedScalarSetup t := by
  let a := runOps (storeWords 424 2 2) s
  let b := runOps (storeWords 424 2 2) t
  have p : Staged 424 2 2 s a := store_effect 424 2 2 s
  have q : Staged 424 2 2 t b := store_effect 424 2 2 t
  have pc : a.pc = b.pc := by rw [p.pc,q.pc,h.pc]
  have sp : a.reg 2 = b.reg 2 := by
    have same : s.regs[2] = t.regs[2] := h.stack
    change a.regs[2] = b.regs[2]
    rw [p.saved,q.saved,same]
  have e1 := store_public 424 2 2 h.pc h.stack
  have kept (j : Crypto.RISCV64.Reg) (eq : s.reg j = t.reg j) : a.reg j = b.reg j := by
    unfold CPU.reg at eq ⊢
    rw [p.saved,q.saved,eq]
  have e2 := digest_public pc (kept _ h.hash) (kept _ h.pool)
  have u : Digested a (runOps digestCode a) := digest_effect left.digest
  have v : Digested b (runOps digestCode b) := digest_effect right.digest
  have pc' : (runOps digestCode a).pc = (runOps digestCode b).pc := by rw [u.pc,v.pc,pc]
  have sp' := u.stack.trans (sp.trans v.stack.symm)
  have e3 := store_public 456 2 2 pc' sp'
  simp only [seedScalarSetup,observations_append,run_append]
  rw [e1,e2,e3]

def initialEvents (s : CPU) :=
  (((observations seedScalarSetup s ++ observations SeedWrite.emit (scalarState s)) ++
    observations seedPad (secondState s)) ++ keyEvents (thirdState s) 32) ++
    observations constantsCode (materialState s)

theorem initial_public {s t : CPU} (h : SetupPair s t) (left : SeedInputs s) (right : SeedInputs t)
    :
    initialEvents s = initialEvents t := by
  have a := left.scalars
  have b := right.scalars
  have pc1 : (scalarState s).pc = (scalarState t).pc := by rw [a.pc,b.pc,h.pc]
  have sp1 := a.stack.trans (h.stack.trans b.stack.symm)
  have key1 := a.key.trans (h.key.trans b.key.symm)
  have ds : SeedWrite.Written (scalarState s) (secondState s) :=
    SeedWrite.emit_effect _
  have es : SeedPadded (secondState s) (thirdState s) :=
    pad_effect _
  have dt : SeedWrite.Written (scalarState t) (secondState t) :=
    SeedWrite.emit_effect _
  have et : SeedPadded (secondState t) (thirdState t) :=
    pad_effect _
  have pc2 : (secondState s).pc = (secondState t).pc := by rw [ds.pc,dt.pc,pc1]
  have sp2 : (secondState s).reg 2 = (secondState t).reg 2 := by
    rw [ds.saved 2 (by decide),dt.saved 2 (by decide),sp1]
  have pc3 : (thirdState s).pc = (thirdState t).pc := by rw [es.pc,et.pc,pc2]
  have sp3 : (thirdState s).reg 2 = (thirdState t).reg 2 := by
    rw [es.stack,et.stack,sp2]
  have key3 : (thirdState s).reg 9 = (thirdState t).reg 9 := by
    rw [es.saved 9 (by decide),et.saved 9 (by decide),
      ds.saved 9 (by decide),dt.saved 9 (by decide),key1]
  have p := SeedWrite.emit_public pc1 sp1
  have q := pad_public pc2
  have u := key_copy_public left.cursor right.cursor left.clear right.clear pc3 key3 sp3
  have l := material_effect left
  have m := material_effect right
  have pc4 : (materialState s).pc = (materialState t).pc := by rw [l.pc,m.pc,h.pc]
  have v := constants_public pc4 (l.stack.trans (h.stack.trans m.stack.symm))
    (l.pool.trans (h.pool.trans m.pool.symm))
  unfold initialEvents
  rw [setup_public h left right,p,q,u,v]

end Crypto.Secp256k1.Sign.RISCV64
