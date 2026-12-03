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
// branding: edit brand/brand.json (name, tab title, logo file in brand/)
const brand = JSON.parse(r('brand/brand.json'));
const ext = (brand.logo.split('.').pop() || '').toLowerCase();
const mime = { svg: 'image/svg+xml', png: 'image/png', jpg: 'image/jpeg', jpeg: 'image/jpeg', webp: 'image/webp', gif: 'image/gif', ico: 'image/x-icon' }[ext];
if (!mime) throw new Error(`brand.json: logo must be .png, .svg, .jpg, .webp, .gif or .ico (got ${brand.logo})`);
const logo = `data:${mime};base64,${fs.readFileSync('brand/' + brand.logo).toString('base64')}`;
const escH = t => String(t).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
let html = r('src/template.html')
  .split('__BRAND_NAME__').join(escH(brand.name)).split('__BRAND_TAB__').join(escH(brand.tabTitle || brand.name)).split('__BRAND_LOGO__').join(logo)
  .replace('<script>', `<script>window.BRAND=${JSON.stringify({ name: brand.name, tabTitle: brand.tabTitle || brand.name }).replace(/</g, '\\u003c')};</script><script>`);
for (const [k, v] of Object.entries(parts)) html = html.split(k).join(v);
fs.mkdirSync('dist', { recursive: true });
fs.writeFileSync('dist/index.html', html);
console.log('built', (html.length / 1024).toFixed(0) + ' KB');
