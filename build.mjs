import fs from 'fs';
const r = p => fs.readFileSync(p, 'utf8');
const safe = s => s.replace(/<\/script/gi, '<\\/script');
let css = r('node_modules/mathquill/build/mathquill.css');
const font = fs.readFileSync('node_modules/mathquill/build/font/Symbola-basic.woff2').toString('base64');
css = css.replace(/@font-face\s*{[^}]*}/, `@font-face{font-family:Symbola;src:url(data:font/woff2;base64,${font}) format("woff2")}`);
const parts = {
  '/*MQCSS*/': css, '/*APPCSS*/': r('src/style.css'),
  '/*JQ*/': safe(r('node_modules/jquery/dist/jquery.min.js')), '/*MQJS*/': safe(r('node_modules/mathquill/build/mathquill.min.js')),
  '/*THREE*/': safe(r('node_modules/three/build/three.min.js')), '/*ENGINE*/': safe(r('src/engine.js')), '/*CAS*/': safe(r('src/cas.js')), '/*G3D*/': safe(r('src/graph3d.js')), '/*APP*/': safe(r('src/app.js')),
};
let html = r('src/template.html');
for (const [k, v] of Object.entries(parts)) html = html.split(k).join(v);
fs.mkdirSync('dist', { recursive: true });
fs.writeFileSync('dist/index.html', html);
console.log('built', (html.length / 1024).toFixed(0) + ' KB');
