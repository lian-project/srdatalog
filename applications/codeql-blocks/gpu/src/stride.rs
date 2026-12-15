macro_rules! stride_plan {
    ($name:ident, $reach:tt) => {
plan!($name, {
    relation Two(x:u32,y:u32);
    relation Four(x:u32,y:u32);
    relation Eight(x:u32,y:u32);
    relation Sixteen(x:u32,y:u32);
    relation Anchor(n:u32,b:u32,p:u32);
    relation Every8(n:u32,b:u32,p:u32);
    relation Every4(n:u32,b:u32,p:u32);
    relation Every2(n:u32,b:u32,p:u32);
}, {
    Two(x,z) :- Step(x,y), Step(y,z);
    Four(x,z) :- Two(x,y), Two(y,z);
    Eight(x,z) :- Four(x,y), Four(y,z);
    Sixteen(x,z) :- Eight(x,y), Eight(y,z);
    Anchor(b,b,p) :- Start(b), let p: u32 = 0;
    Anchor(n,b,q) :- Anchor(a,b,p), Sixteen(a,n), let q: u32 = *p + 16;
    Every8(n,b,p) :- Anchor(n,b,p);
    Every8(n,b,q) :- Anchor(a,b,p), Eight(a,n), let q: u32 = *p + 8;
    Every4(n,b,p) :- Every8(n,b,p);
    Every4(n,b,q) :- Every8(a,b,p), Four(a,n), let q: u32 = *p + 4;
    Every2(n,b,p) :- Every4(n,b,p);
    Every2(n,b,q) :- Every4(a,b,p), Two(a,n), let q: u32 = *p + 2;
    Primitive(n,b,p) :- Every2(n,b,p);
    Primitive(n,b,q) :- Every2(a,b,p), Step(a,n), let q: u32 = *p + 1;
}, $reach);
    };
}
