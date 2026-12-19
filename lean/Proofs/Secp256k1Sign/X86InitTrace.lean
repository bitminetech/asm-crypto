import Proofs.Secp256k1Sign.X86ConstantTrace
import Proofs.Secp256k1Sign.X86Material

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open ECDH.X86_64 (parentTrace trace_append)

set_option maxHeartbeats 4800000
set_option maxRecDepth 35000

attribute [local irreducible] runOps parentTrace


structure SetupPair (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  key : s.regs.get .r12 = t.regs.get .r12
  hash : s.regs.get .rsi = t.regs.get .rsi
  pool : s.regs.get .r15 = t.regs.get .r15

theorem setup_public {s t : Cpu} (h : SetupPair s t) (left : SeedInputs s) (right : SeedInputs t) :
    parentTrace seedScalarSetup s = parentTrace seedScalarSetup t := by
  let a := runOps (storeWords 424) s
  let b := runOps (storeWords 424) t
  have p : Staged 424 s a := store_effect 424 s left.live
  have q : Staged 424 t b := store_effect 424 t right.live
  have pc : a.rip = b.rip := by rw [p.pc,q.pc,h.pc]
  have sp : a.regs.get .rsp = b.regs.get .rsp := by
    rw [p.saved,q.saved,h.stack]
  have e1 := store_public 424 h.pc h.stack left.live right.live
  have e2 := digest_public pc (by rw [p.saved,q.saved,h.hash]) (by rw [p.saved,q.saved,h.pool])
    left.digest right.digest
  have u : Digested a (runOps digestCode a) := digest_effect left.digest
  have v : Digested b (runOps digestCode b) := digest_effect right.digest
  have pc' : (runOps digestCode a).rip = (runOps digestCode b).rip := by rw [u.pc,v.pc,pc]
  have sp' := u.stack.trans (sp.trans v.stack.symm)
  have e3 := store_public 456 pc' sp' u.live v.live
  simp only [seedScalarSetup,trace_append,execute_append]
  rw [e1,e2,e3]

def initialEvents (s : Cpu) :=
  (((parentTrace seedScalarSetup s ++ parentTrace seedPad (scalarState s)) ++
    parentTrace SeedWrite.emit (secondState s)) ++ parentTrace copyKey (thirdState s)) ++
    parentTrace constantsCode (materialState s)

theorem initial_public {s t : Cpu} (h : SetupPair s t) (left : SeedInputs s) (right : SeedInputs t)
    :
    initialEvents s = initialEvents t := by
  have a := left.scalars
  have b := right.scalars
  have pc1 : (scalarState s).rip = (scalarState t).rip := by rw [a.pc,b.pc,h.pc]
  have sp1 := a.stack.trans (h.stack.trans b.stack.symm)
  have key1 := a.key.trans (h.key.trans b.key.symm)
  have ds : SeedPadded (scalarState s) (secondState s) :=
    pad_effect _ a.live
  have es : SeedWrite.Written (secondState s) (thirdState s) :=
    SeedWrite.emit_effect _ ds.live
  have dt : SeedPadded (scalarState t) (secondState t) :=
    pad_effect _ b.live
  have et : SeedWrite.Written (secondState t) (thirdState t) :=
    SeedWrite.emit_effect _ dt.live
  have pc2 : (secondState s).rip = (secondState t).rip := by rw [ds.pc,dt.pc,pc1]
  have sp2 : (secondState s).regs.get .rsp = (secondState t).regs.get .rsp := by
    rw [ds.stack,dt.stack,sp1]
  have pc3 : (thirdState s).rip = (thirdState t).rip := by rw [es.pc,et.pc,pc2]
  have sp3 : (thirdState s).regs.get .rsp = (thirdState t).regs.get .rsp := by
    rw [es.saved .rsp (by decide),et.saved .rsp (by decide),sp2]
  have key3 : (thirdState s).regs.get .r12 = (thirdState t).regs.get .r12 := by
    rw [es.saved .r12 (by decide),et.saved .r12 (by decide),
      ds.saved .r12 (by decide),dt.saved .r12 (by decide),key1]
  have p := pad_public pc1 sp1 a.live b.live
  have q := SeedWrite.emit_public pc2 sp2 ds.live dt.live
  have u := key_copy_public pc3 key3 sp3 es.live et.live
  have l := material_effect left
  have m := material_effect right
  have pc4 : (materialState s).rip = (materialState t).rip := by rw [l.pc,m.pc,h.pc]
  have v := constants_public pc4 (l.stack.trans (h.stack.trans m.stack.symm))
    (l.pool.trans (h.pool.trans m.pool.symm)) l.live m.live
  unfold initialEvents
  rw [setup_public h left right,p,q,u,v]

end Crypto.Secp256k1.Sign.X86_64
