import Proofs.Secp256k1Sign.ARMConstantTrace
import Proofs.Secp256k1Sign.ARMMaterial

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open ECDH.ARM64 (Reads run_append)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxHeartbeats 4800000
set_option maxRecDepth 35000

attribute [local irreducible] runDecoded decodedEvents


structure SetupPair (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  key : s.readReg64 .x19 = t.readReg64 .x19
  hash : s.readReg64 .x20 = t.readReg64 .x20
  pool : s.readReg64 .x26 = t.readReg64 .x26

theorem setup_public {s t : State} (h : SetupPair s t) (left : SeedInputs s) (right : SeedInputs t) :
    decodedEvents seedScalarSetup s = decodedEvents seedScalarSetup t := by
  let a := runDecoded (storeWords 424) s
  let b := runDecoded (storeWords 424) t
  have p : Staged 424 s a := store_effect 424 s left.secret
  have q : Staged 424 t b := store_effect 424 t right.secret
  have pc : a.pc = b.pc := by rw [p.pc,q.pc,h.pc]
  have sp : a.sp = b.sp := by
    rw [p.stack,q.stack,h.stack]
  have e1 := store_public 424 h.pc h.stack left.secret right.secret
  have known : Crypto.AES128CTR.ARM64.PublicRegisters [20,26] a b := by
    refine ⟨pc,sp,?_⟩
    intro j hj
    simp at hj
    rcases hj with rfl | rfl
    · exact (p.saved _ (by decide)).trans (h.hash.trans (q.saved _ (by decide)).symm)
    · exact (p.saved _ (by decide)).trans (h.pool.trans (q.saved _ (by decide)).symm)
  have e2 := digest_public known left.digest right.digest
  have u : Digested a (runDecoded digestCode a) := digest_effect left.digest
  have v : Digested b (runDecoded digestCode b) := digest_effect right.digest
  have pc' : (runDecoded digestCode a).pc = (runDecoded digestCode b).pc := by rw [u.pc,v.pc,pc]
  have sp' := u.stack.trans (sp.trans v.stack.symm)
  have e3 := store_public 456 pc' sp'
    (by rw [u.memory,u.stack,p.stack];exact left.reduced)
    (by rw [v.memory,v.stack,q.stack];exact right.reduced)
  simp only [seedScalarSetup,decodedEvents_append,run_append]
  rw [e1,e2,e3]

def initialEvents (s : State) :=
  (((decodedEvents seedScalarSetup s ++ decodedEvents seedPad (scalarState s)) ++
    decodedEvents SeedWrite.emit (secondState s)) ++ decodedEvents copyKey (thirdState s)) ++
    decodedEvents constantsCode (materialState s)

theorem initial_public {s t : State} (h : SetupPair s t) (left : SeedInputs s) (right : SeedInputs t)
    (ls : ConstantAccess (materialState s)) (rs : ConstantAccess (materialState t)) :
    initialEvents s = initialEvents t := by
  have a := left.scalars
  have b := right.scalars
  have pc1 : (scalarState s).pc = (scalarState t).pc := by rw [a.pc,b.pc,h.pc]
  have sp1 := a.stack.trans (h.stack.trans b.stack.symm)
  have key1 := a.key.trans (h.key.trans b.key.symm)
  have ds : SeedPadded (scalarState s) (secondState s) :=
    pad_effect _ left.align left.pad
  have es : SeedWrite.Written (secondState s) (thirdState s) :=
    SeedWrite.emit_effect _ left.encoded
  have dt : SeedPadded (scalarState t) (secondState t) :=
    pad_effect _ right.align right.pad
  have et : SeedWrite.Written (secondState t) (thirdState t) :=
    SeedWrite.emit_effect _ right.encoded
  have pc2 : (secondState s).pc = (secondState t).pc := by rw [ds.pc,dt.pc,pc1]
  have sp2 : (secondState s).sp = (secondState t).sp := by
    rw [ds.stack,dt.stack,sp1]
  have pc3 : (thirdState s).pc = (thirdState t).pc := by rw [es.pc,et.pc,pc2]
  have sp3 : (thirdState s).sp = (thirdState t).sp := by
    rw [es.stack,et.stack,sp2]
  have key3 : (thirdState s).readReg64 .x19 = (thirdState t).readReg64 .x19 := by
    rw [es.key,et.key]
    simp [State.readReg64,ds.regs,dt.regs] at key1 ⊢
    exact key1
  have p := pad_public pc1 sp1 left.align right.align left.pad right.pad
  have q := SeedWrite.emit_public ⟨pc2,sp2,by simp⟩ (ds.live.trans a.live) (dt.live.trans b.live)
    left.encoded right.encoded
  have u := key_copy_public pc3 sp3 key3 left.source right.source left.dest right.dest
  have l := material_effect left
  have m := material_effect right
  have pc4 : (materialState s).pc = (materialState t).pc := by rw [l.pc,m.pc,h.pc]
  have v := constants_public pc4 (l.stack.trans (h.stack.trans m.stack.symm))
    (l.pool.trans (h.pool.trans m.pool.symm)) ls rs
  unfold initialEvents
  rw [setup_public h left right,p,q,u,v]

end Crypto.Secp256k1.Sign.ARM64
